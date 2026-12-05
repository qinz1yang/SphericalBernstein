import Cartan.Defs

noncomputable section

open Filter Set Complex
open scoped Topology ContDiff

namespace Cartan.SpatialHolomorphicJets

variable {space value : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
  [NormedAddCommGroup value] [NormedSpace ℂ value]

structure Regular (domain : Set space) (family : ℂ × space → value) : Prop where
  smooth : ∀ point, point.2 ∈ domain → ContDiffAt ℝ ∞ family point
  holomorphic : ∀ site ∈ domain, Differentiable ℂ (fun param => family (param, site))

theorem slice_derivative {family : ℂ × space → value} {point : ℂ × space}
    (smooth : DifferentiableAt ℝ family point) (dir : ℂ) :
    fderiv ℝ (fun param => family (param, point.2)) point.1 dir = fderiv ℝ family point (dir, 0) := by
  have eqn := (smooth.hasFDerivAt.comp point.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) point.1 point.2)).fderiv
  simpa [Function.comp_def] using congrArg (fun lin : ℂ →L[ℝ] value => lin dir) eqn

theorem Regular.directional {domain : Set space} {family : ℂ × space → value}
    (regular : Regular domain family) (opened : IsOpen domain) (direction : ℂ × space) :
    Regular domain (fun point => fderiv ℝ family point direction) := by
  have smooth (point : ℂ × space) (member : point.2 ∈ domain) (along : ℂ × space) :
      ContDiffAt ℝ ∞ (fun pos => fderiv ℝ family pos along) point :=
    ((regular.smooth _ member).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine ⟨fun point member => smooth point member _, ?_⟩
  intro site member param
  let point : ℂ × space := (param, site)
  have hp : point.2 ∈ domain := member
  have sd := (regular.smooth point hp).fderiv_right (m := ∞) (by simp)
  have second (along offset : ℂ × space) :
      fderiv ℝ (fun pos => fderiv ℝ family pos along) point offset =
        fderiv ℝ (fderiv ℝ family) point offset along := by
    rw [fderiv_clm_apply (sd.differentiableAt (by simp)) (differentiableAt_const along)]
    simp
  have symm := (regular.smooth point hp).isSymmSndFDerivAt (by simp)
  have eqn : (fun pos => fderiv ℝ family pos (I, 0)) =ᶠ[𝓝 point]
      (fun pos => I • fderiv ℝ family pos (1, 0)) := by
    filter_upwards [(opened.preimage continuous_snd).mem_nhds hp] with pos hpos
    have hd := (regular.smooth pos hpos).differentiableAt (by simp)
    rw [← slice_derivative hd I, ← slice_derivative hd 1]
    exact (differentiableAt_complex_iff_differentiableAt_real.mp (regular.holomorphic _ hpos pos.1)).2
  have deqn := congrArg (fun lin : (ℂ × space) →L[ℝ] value => lin direction) eqn.fderiv_eq
  rw [fderiv_fun_const_smul ((smooth point hp _).differentiableAt (by simp))] at deqn
  simp only [smul_apply, second] at deqn
  have hd := (smooth point hp direction).differentiableAt (by simp)
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def, point] using hd.comp param (hasFDerivAt_prodMk_left (𝕜 := ℝ) param site).differentiableAt
  change fderiv ℝ (fun arg => fderiv ℝ family (arg, point.2) direction) point.1 I =
    I • fderiv ℝ (fun arg => fderiv ℝ family (arg, point.2) direction) point.1 1
  rw [slice_derivative hd I, slice_derivative hd 1, second, second,
    symm.eq (I, 0) direction, symm.eq (1, 0) direction]
  exact deqn

theorem Regular.congr {domain : Set space} {family other : ℂ × space → value}
    (regular : Regular domain family) (opened : IsOpen domain)
    (same : ∀ point, point.2 ∈ domain → family point = other point) : Regular domain other := by
  refine ⟨fun point member => (regular.smooth point member).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(opened.preimage continuous_snd).mem_nhds member] with pos hpos
    exact (same pos hpos).symm
  · intro site member
    simpa only [← funext fun param => same (param, site) member] using regular.holomorphic site member

theorem Regular.derivAxis {domain : Set (ℝ × ℝ)} {family : ℂ → Field value}
    (regular : Regular domain (fun point => family point.1 point.2.1 point.2.2))
    (opened : IsOpen domain) (axis : Fin 2) :
    Regular domain (fun point => Cartan.derivAxis axis (family point.1) point.2.1 point.2.2) := by
  let direction : ℂ × ℝ × ℝ := if axis = 0 then (0, 1, 0) else (0, 0, 1)
  apply (regular.directional opened direction).congr opened
  rintro ⟨param, beta, label⟩ member
  have hd := (regular.smooth (param, beta, label) member).differentiableAt (by simp)
  by_cases hz : axis = 0
  · have path : HasDerivAt (fun radial : ℝ => (param, radial, label)) (0, 1, 0) beta :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    simpa [Cartan.derivAxis, direction, hz, Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt beta path).deriv.symm
  · have path : HasDerivAt (fun angular : ℝ => (param, beta, angular)) (0, 0, 1) label :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    simpa [Cartan.derivAxis, direction, hz, Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt label path).deriv.symm

end Cartan.SpatialHolomorphicJets
