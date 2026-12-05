import Mathlib

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.BoundedSlopeGraphProjection

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]

theorem smooth_graph {foot : Space → Space} {rise value : Space → ℝ} {base : Space} {bound : ℝ}
    (footSmooth : ContDiffAt ℝ ∞ foot base) (riseSmooth : ContDiffAt ℝ ∞ rise base)
    (rank : Injective ((fderiv ℝ foot base).prod (fderiv ℝ rise base)))
    (principal : base ∈ closure {point : Space | ∀ direction, ‖fderiv ℝ rise point direction‖ ≤
      bound * ‖fderiv ℝ foot point direction‖})
    (represents : ∀ᶠ point in 𝓝 base, value (foot point) = rise point) : ContDiffAt ℝ ∞ value (foot base) := by
  have noVertical (direction : Space) : ‖fderiv ℝ rise base direction‖ ≤ bound * ‖fderiv ℝ foot base direction‖ := by
    have left : ContinuousAt (fun point => ‖fderiv ℝ rise point direction‖) base :=
      ((riseSmooth.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.norm
    have right : ContinuousAt (fun point => bound * ‖fderiv ℝ foot point direction‖) base :=
      continuousAt_const.mul (((footSmooth.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.norm)
    exact le_of_tendsto_of_tendsto_of_frequently left right
      ((mem_closure_iff_frequently.mp principal).mono fun point hp => hp direction)
  have injective : Injective (fderiv ℝ foot base) := by
    intro left right equal
    have vanishes : fderiv ℝ foot base (left - right) = 0 := by rw [map_sub, equal, sub_self]
    have estimate := noVertical (left - right)
    rw [vanishes, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at estimate
    exact rank (Prod.ext equal estimate)
  let equiv := (LinearEquiv.ofInjectiveEndo (fderiv ℝ foot base).toLinearMap injective).toContinuousLinearEquiv
  have rule : HasFDerivAt foot equiv.toContinuousLinearMap base :=
    (footSmooth.differentiableAt (by simp)).hasFDerivAt
  let inverse := footSmooth.localInverse rule (by simp)
  have center : inverse (foot base) = base := footSmooth.localInverse_apply_image rule (by simp)
  have invSmooth : ContDiffAt ℝ ∞ inverse (foot base) := footSmooth.to_localInverse rule (by simp)
  have inverseLaw : ∀ᶠ point in 𝓝 (foot base), foot (inverse point) = point :=
    (footSmooth.hasStrictFDerivAt' rule (by simp)).eventually_right_inverse
  have limit := invSmooth.continuousAt.tendsto
  rw [center] at limit
  apply ((center.symm ▸ riseSmooth).comp (foot base) invSmooth).congr_of_eventuallyEq
  filter_upwards [limit.eventually represents, inverseLaw] with point rep law
  simpa [law] using rep

end Cartan.BoundedSlopeGraphProjection
