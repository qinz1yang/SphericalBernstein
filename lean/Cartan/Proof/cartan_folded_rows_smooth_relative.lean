import Cartan.Spec.cartan_folded_rows_smooth_relative
import Cartan.Lib.ClampedSplineSmoothing

namespace Cartan.Proof

open Set Filter Folded FoldedCenterPreparation ClampedSplineExtension
open scoped Topology ContDiff

theorem cartan_folded_rows_smooth_relative : Cartan.Spec.cartan_folded_rows_smooth_relative := by
  intro data param tolerance ht
  let collar := clampedKnot 512 14 / 2
  let coeff := fun (band : Fin 96) (index : Fin 525) => (fitControl data.profile band index param).re
  let extended := fun (band : Fin 96) (x : ℝ) => ∑ index : Fin 525,
    coeff band index * extension 511 13 index.val x
  have exact_rows (band : Fin 96) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      extended band x = fittedRows data param band x := by
    apply Finset.sum_congr rfl
    intro index _
    rw [extension_eq index hx, mul_comm]
  have approx (band : Fin 96) : RelativeSixJetApproximation.Approximable collar (1 - collar)
      (extended band) := RelativeSixJetApproximation.sum Finset.univ _ fun index _ =>
    RelativeSixJetApproximation.const_mul (coeff band index)
      (ClampedSplineSmoothing.extension_approximable 511 index.val le_rfl)
  choose rows hs he hj using fun band => (approx band).2 tolerance ht
  refine ⟨rows, fun band => ⟨hs band, fun x hx hcap => (he band x hcap).trans (exact_rows band hx)⟩, ?_⟩
  intro band order ho x hx
  have same : extended band =ᶠ[𝓝 x] fittedRows data param band := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using exact_rows band ⟨hy.1.le, hy.2.le⟩
  rw [← (same.iteratedDeriv order).eq_of_nhds]
  exact hj band order ho x

end Cartan.Proof
