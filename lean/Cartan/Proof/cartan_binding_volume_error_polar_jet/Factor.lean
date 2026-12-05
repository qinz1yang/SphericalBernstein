import Cartan.Lib.FoldedBindingCollar

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingPolarVolume

open Folded FoldedBindingCollar

private def sample (radial : ℝ) (angular : Vec 3) : Vec 4 :=
  !₂[radial * angular 0, radial * angular 1, √(1 - radial ^ 2), radial * angular 2]

def factor {dim : ℕ} (point normal : ℝ × ℝ → Vec 3) (curvature : Fin 4 → ℝ × ℝ → ℝ)
    (core : Vec (dim + 6) → ℝ) (state : Vec dim × (ℝ × ℝ) × ℝ) : ℝ :=
  let pair := state.2.1
  let height := state.2.2
  let angular := Real.cos height • point pair + Real.sin height • normal pair
  let value := fun direction => core (meridianPoint state.1 (sample pair.1 direction))
  (∏ index, (Real.cos height - curvature index pair * Real.sin height)) * value angular -
    value (point pair)

theorem factor_zero {dim : ℕ} (point normal : ℝ × ℝ → Vec 3) (curvature : Fin 4 → ℝ × ℝ → ℝ)
    (core : Vec (dim + 6) → ℝ) (axis : Vec dim) (pair : ℝ × ℝ) :
    factor point normal curvature core (axis, pair, 0) = 0 := by simp [factor]

private theorem smooth_meridian {dim : ℕ} :
    ContDiff ℝ ∞ (fun data : Vec dim × Vec 4 => meridianPoint data.1 data.2) := by
  have entry (index : Fin 4) : ContDiff ℝ ∞ (fun data : Vec dim × Vec 4 => data.2 index) :=
    (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp contDiff_snd
  have diagonal : ContDiff ℝ ∞ (fun data : Vec dim × Vec 4 => !₂[data.2 0, data.2 1, 0, 0, 0]) := by
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> first | exact entry _ | exact contDiff_const
  unfold meridianPoint
  apply (coordinates dim).symm.toContinuousLinearEquiv.contDiff.comp
  apply WithLp.contDiff_toLp.comp
  apply ContDiff.prodMk ((entry 2).smul contDiff_fst)
  exact WithLp.contDiff_toLp.comp ((frame.toContinuousLinearEquiv.contDiff.comp diagonal).prodMk (entry 3))

private theorem smooth_sample {domain : Type*} [NormedAddCommGroup domain] [NormedSpace ℝ domain]
    {radial : domain → ℝ} {angular : domain → Vec 3} {base : domain}
    (hradial : ContDiffAt ℝ ∞ radial base) (hangular : ContDiffAt ℝ ∞ angular base)
    (inside : 0 < 1 - radial base ^ 2) :
    ContDiffAt ℝ ∞ (fun value => sample (radial value) (angular value)) base := by
  have entry (index : Fin 3) := hradial.mul (contDiffAt_euclidean.mp hangular index)
  have axial : ContDiffAt ℝ ∞ (fun value => √(1 - radial value ^ 2)) base :=
    (contDiffAt_const.sub (hradial.pow 2)).sqrt inside.ne'
  apply contDiffAt_euclidean.mpr
  intro index
  fin_cases index <;> first | exact entry _ | exact axial

set_option maxHeartbeats 1000000 in
theorem factor_smooth {dim : ℕ} {point normal : ℝ × ℝ → Vec 3} {curvature : Fin 4 → ℝ × ℝ → ℝ}
    {core : Vec (dim + 6) → ℝ} (hcore : ContDiff ℝ ∞ core) (base : Vec dim × (ℝ × ℝ) × ℝ)
    (hpoint : ContDiffAt ℝ ∞ point base.2.1) (hnormal : ContDiffAt ℝ ∞ normal base.2.1)
    (hcurv : ∀ index, ContDiffAt ℝ ∞ (curvature index) base.2.1) (inside : 0 < 1 - base.2.1.1 ^ 2) :
    ContDiffAt ℝ ∞ (factor point normal curvature core) base := by
  have pair : ContDiffAt ℝ ∞ (fun state : Vec dim × (ℝ × ℝ) × ℝ => state.2.1) base := by fun_prop
  have radial : ContDiffAt ℝ ∞ (fun state : Vec dim × (ℝ × ℝ) × ℝ => state.2.1.1) base := by fun_prop
  have height : ContDiffAt ℝ ∞ (fun state : Vec dim × (ℝ × ℝ) × ℝ => state.2.2) base := by fun_prop
  have pointAt := hpoint.comp base pair
  have normalAt := hnormal.comp base pair
  have turn := (height.cos.smul pointAt).add (height.sin.smul normalAt)
  have forceAt (angular : Vec dim × (ℝ × ℝ) × ℝ → Vec 3) (smooth : ContDiffAt ℝ ∞ angular base) :
      ContDiffAt ℝ ∞ (fun state => core (meridianPoint state.1 (sample state.2.1.1 (angular state)))) base := by
    have sampleAt := smooth_sample radial smooth inside
    have axisAt : ContDiffAt ℝ ∞ (fun state : Vec dim × (ℝ × ℝ) × ℝ => state.1) base := contDiffAt_fst
    have joint := axisAt.prodMk sampleAt
    have meridian := (smooth_meridian (dim := dim)).contDiffAt.comp base joint
    exact hcore.contDiffAt.comp base meridian
  have ratio : ContDiffAt ℝ ∞ (fun state : Vec dim × (ℝ × ℝ) × ℝ => ∏ index,
      (Real.cos state.2.2 - curvature index state.2.1 * Real.sin state.2.2)) base :=
    contDiffAt_prod (t := Finset.univ) (f := fun index (state : Vec dim × (ℝ × ℝ) × ℝ) =>
      Real.cos state.2.2 - curvature index state.2.1 * Real.sin state.2.2)
      (fun index _ => height.cos.sub (((hcurv index).comp base pair).mul height.sin))
  exact (ratio.mul (forceAt _ turn)).sub (forceAt _ pointAt)

theorem error_eq {dim : ℕ} {param : ℝ} {sectionMap : Field (Vec 4)}
    (polar : PolarFrame param sectionMap) (curvature : Fin 4 → ℝ × ℝ → ℝ)
    (core : Vec (dim + 6) → ℝ) (axis : Vec dim) (coord : Coords 6)
    (label : coord 1 ∈ Ioo 0 (Real.pi / 6)) (small : radiusAt param (coord 0) < polar.width)
    (nonneg : 0 ≤ radiusAt param (coord 0))
    (curvEq : ∀ index, (measureSlice (sectionSlice sectionMap) param (coord 0) (coord 1)).curv index =
      curvature index (radiusAt param (coord 0), coord 1))
    (traceEq : core (meridianPoint axis (dilatedSection param sectionMap
        (sectionBeta sectionMap (coord 0) (coord 1)) (coord 1))) =
      (physicalGeometry dim (dilatedSection param sectionMap) (sectionBeta sectionMap (coord 0) (coord 1)) (coord 1)).trace) :
    volumeError param sectionMap core axis coord = radiusAt param (coord 0) *
      factor polar.point polar.normal curvature core (axis, (radiusAt param (coord 0), coord 1), coord 2) := by
  let radial := radiusAt param (coord 0)
  let pair := (radial, coord 1)
  obtain ⟨pointEq, normalEq, sampleEq⟩ := polar.samples (coord 0) (coord 1) label small
  change dilatedSection param sectionMap _ _ = sample radial (polar.point pair) at sampleEq
  have inside : radial < 1 := small.trans polar.small
  have recover : √(1 - (sample radial (polar.point pair) 2) ^ 2) = radial := by
    change √(1 - √(1 - radial ^ 2) ^ 2) = radial
    rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq nonneg]
  simp only [volumeError, ← traceEq, sampleEq, recover, parallelSlice, pointEq, normalEq, curvEq]
  rfl

end Cartan.BindingPolarVolume
