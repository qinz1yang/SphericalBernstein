import Cartan.Lib.AngularBochnerRegularity
import Cartan.Lib.FoldedAffineWallQuotient
import Cartan.Lib.SignedRadialStrips

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.EvenCylinderDriftTrace

open AngularCylinder FoldedAffineWallQuotient

variable {size : ℕ}

private abbrev clock : Point size →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vector size)

private def timeQuotient (field : Point size → ℝ) : Point size → ℝ :=
  divide clock 0 (1, 0) field

private def speed (field : Point size → ℝ) (point : Point size) := (grad field point).1

private def sine (point : Point size) := Real.sinh point.1

private theorem sine_reg : ContDiff ℝ ∞ (@sine size) := Real.contDiff_sinh.comp contDiff_fst

private theorem quotient_off {field : Point size → ℝ} {point : Point size} (off : point.1 ≠ 0) :
    timeQuotient field point = field point / point.1 := by
  simp [timeQuotient, divide, clock, off]

private theorem sine_quotient_regular (point : Point size) : ContDiffAt ℝ ∞ (timeQuotient sine) point := by
  apply divide_smooth clock 0 (1, 0) rfl (.of_forall fun _ => sine_reg.contDiffAt)
  exact .of_forall fun site (eqn : site.1 = 0) => by simp [sine, eqn]

private theorem sine_quotient_ne (point : Point size) : timeQuotient sine point ≠ 0 := by
  by_cases onFace : point.1 = 0
  · have jet := (Real.hasDerivAt_sinh point.1).comp_hasFDerivAt point (clock (size := size)).hasFDerivAt
    have atFace : clock point = 0 := onFace
    simp only [timeQuotient, divide, atFace, ite_true]
    change fderiv ℝ (Real.sinh ∘ Prod.fst) point ((1, 0) : Point size) ≠ 0
    rw [jet.fderiv]
    simp [clock, onFace]
  · rw [quotient_off onFace]
    exact div_ne_zero (Real.sinh_ne_zero.mpr onFace) onFace

private theorem speed_zero {field : Point size → ℝ} {point : Point size} (onFace : point.1 = 0)
    (regular : ContDiffAt ℝ ∞ field point) (even : ∀ᶠ site in 𝓝 point, field (reflectTime site) = field site) :
    speed field point = 0 := by
  have base : ((0 : ℝ), point.2) = point := Prod.ext onFace.symm rfl
  have line : HasDerivAt (fun time : ℝ => (time, point.2)) ((1, 0) : Point size) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 point.2)
  have reverse : HasDerivAt (fun time : ℝ => (-time, point.2)) ((-1, 0) : Point size) 0 :=
    (hasDerivAt_id 0).neg.prodMk (hasDerivAt_const 0 point.2)
  have tends : Tendsto (fun time : ℝ => (time, point.2)) (𝓝 0) (𝓝 point) := base ▸ line.continuousAt
  have same : (fun time : ℝ => field (-time,point.2)) =ᶠ[𝓝 0] fun time => field (time,point.2) :=
    tends.eventually even
  have jet := (regular.differentiableAt (by simp)).hasFDerivAt
  have direct := jet.comp_hasDerivAt_of_eq 0 line base.symm
  have back := jet.comp_hasDerivAt_of_eq 0 reverse (by simpa using base.symm)
  have equal := back.unique (direct.congr_of_eventuallyEq same)
  change fderiv ℝ field point (-1, 0) = fderiv ℝ field point (1, 0) at equal
  rw [show ((-1, 0) : Point size) = -((1, 0) : Point size) by simp, map_neg] at equal
  change fderiv ℝ field point (1, 0) = 0
  linarith

private theorem unweighted_regular {field : Point size → ℝ} {point : Point size}
    (regular : ContDiffAt ℝ ∞ field point) (nonzero : length (grad field point) ≠ 0) :
    ContDiffAt ℝ ∞ (parallelTrace (fun _ => 0) field) point := by
  have len := Bochner.smoothLength (gradSmoothAt regular) nonzero
  have entry (vec : Point size) := Bochner.smoothHessian regular
    (Bochner.smoothProjection regular nonzero (contDiffAt_const (c := vec)))
    (Bochner.smoothProjection regular nonzero (contDiffAt_const (c := vec)))
  exact len.mul ((contDiffAt_const.sub (((entry (1, 0)).add
    (ContDiffAt.sum fun idx _ => entry (0, EuclideanSpace.single idx 1))).div len nonzero)).sub
    (contDiffAt_const.mul (Bochner.smoothNormal regular nonzero).fst))

def trace (param : ℝ) (field : Point size → ℝ) (point : Point size) : ℝ :=
  let radial := Real.sqrt param * sine point
  parallelTrace (fun _ => 0) field point - (3 - 5 * radial ^ 2) * timeQuotient (speed field) point /
    (Real.sqrt param * Real.sqrt (radial ^ 2 + param) * timeQuotient sine point)

theorem trace_smoothAt {param : ℝ} (positive : 0 < param) {domain : Set (Point size)}
    {field : Point size → ℝ} (opened : IsOpen domain) (smooth : ContDiffOn ℝ ∞ field domain)
    (even : ∀ site ∈ domain, field (reflectTime site) = field site) {point : Point size}
    (inside : point ∈ domain) (nonzero : length (grad field point) ≠ 0) :
    ContDiffAt ℝ ∞ (trace param field) point := by
  have near : ∀ᶠ site in 𝓝 point, site ∈ domain := opened.mem_nhds inside
  have reg (site : Point size) (member : site ∈ domain) := smooth.contDiffAt (opened.mem_nhds member)
  have rate : ContDiffAt ℝ ∞ (timeQuotient (speed field)) point := by
    apply divide_smooth clock 0 (1, 0) rfl
    · exact near.mono fun site member => (gradSmoothAt (reg site member)).fst
    · filter_upwards [near] with site member
      exact fun eqn => speed_zero eqn (reg site member)
        (Filter.mem_of_superset (opened.mem_nhds member) fun arg argIn => even arg argIn)
  let radial := fun site : Point size => Real.sqrt param * sine site
  have radialReg : ContDiffAt ℝ ∞ radial point := contDiffAt_const.mul sine_reg.contDiffAt
  have square : 0 < radial point ^ 2 + param := by positivity
  exact (unweighted_regular (reg point inside) nonzero).sub
    (((contDiffAt_const.sub (contDiffAt_const.mul (radialReg.pow 2))).mul rate).div
      ((contDiffAt_const.mul (((radialReg.pow 2).add contDiffAt_const).sqrt square.ne')).mul
        (sine_quotient_regular point))
      (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr positive).ne' (Real.sqrt_pos.mpr square).ne')
        (sine_quotient_ne point)))

theorem trace_off_face {param : ℝ} (positive : 0 < param) {field : Point size → ℝ} {point : Point size}
    (off : point.1 ≠ 0) (nonzero : length (grad field point) ≠ 0) :
    trace param field point = parallelTrace (radialDrift param) field point := by
  have driftTerm : length (grad field point) * (unitNormal field point).1 = speed field point := by
    change length (grad field point) * ((length (grad field point))⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ nonzero, one_mul]
    rfl
  have split : parallelTrace (radialDrift param) field point = parallelTrace (fun _ => 0) field point -
      radialDrift param point.1 * speed field point := by
    rw [← driftTerm]
    simp only [parallelTrace, weightedMean, zero_mul, sub_zero]
    ring
  rw [split]
  unfold trace
  rw [quotient_off off, quotient_off off]
  simp only [sine, radialDrift, radialVariable, ite_eq_right positive.ne']
  congr 1
  have root : Real.sqrt ((Real.sqrt param * Real.sinh point.1) ^ 2 + param) ≠ 0 := by positivity
  field_simp [off, (Real.sinh_ne_zero.mpr off), (Real.sqrt_pos.mpr positive).ne', root]

end Cartan.EvenCylinderDriftTrace
