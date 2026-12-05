import Cartan.Spec.folded_cayley_source_hemisphere_differential
import Cartan.Proof.folded_cayley_source_hemisphere_differential.Active
import Cartan.Proof.folded_cayley_source_hemisphere_differential.Orbit
import Cartan.Proof.folded_cayley_source_hemisphere_differential.Smooth
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedTubeMeridianDualControl

noncomputable section

namespace Cartan.Proof

open BindingCayleyColumns FoldedCayleyMatrixScalarChart CayleySourceHemisphere

theorem folded_cayley_source_hemisphere_differential :
    Cartan.Spec.folded_cayley_source_hemisphere_differential := by
  intro site
  let base := center (site 0) (site 1) (site 2)
  have smooth : ContDiffAt ℝ 3 sourceChart base := smooth_at_center (site 0) (site 1) (site 2)
  refine ⟨smooth, fun regular => ?_⟩
  have columns (index : Fin 6) : coordinateDeriv sourceChart base index =
      Pi.single index (weights (site 1) index) := by
    refine Fin.addCases (m := 3) (n := 3) (active_column (site 0) (site 1) (site 2))
      (fun axis => ?_) index
    rw [show base = center (site 0) (site 1) (site 2) from rfl, orbit_column]
    funext slot
    fin_cases axis <;> fin_cases slot <;>
      simp [retain, FoldedTubeCayleyGapColumns.orbitColumns, weights, Pi.single_apply, Fin.natAdd]
  have diagonal (vec : Coords 6) (slot : Fin 6) :
      fderiv ℝ sourceChart base vec slot = vec slot * weights (site 1) slot := by
    rw [← FoldedTubeMeridianDualControl.differential_sum (smooth.differentiableAt (by norm_num)) vec]
    simp_rw [columns]
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have gaps := FoldedBufferedVolumeRatio.source_gap_positive regular.1
  have nonzero (slot : Fin 6) : weights (site 1) slot ≠ 0 := by
    fin_cases slot
    · exact one_ne_zero
    · exact (gaps 0).ne'
    · exact one_ne_zero
    · exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (gaps 0).ne'
    · exact mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (gaps 1).ne'
    · exact mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (gaps 2).ne'
  have injective : Function.Injective (fderiv ℝ sourceChart base) := by
    intro first second equal
    funext slot
    apply mul_right_cancel₀ (nonzero slot)
    simpa only [diagonal] using congrFun equal slot
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ sourceChart base).toLinearMap injective).toContinuousLinearEquiv, rfl⟩

end Cartan.Proof
