import Cartan.Spec.folded_active_cometric_jet_length_bound
import Cartan.Lib.SlabChristoffelGramRestriction

namespace Cartan.Proof

open BindingMeridianBlockAlgebra FoldedFrozenJetWindow FoldedTubeVolumeJets

theorem folded_active_cometric_jet_length_bound : Cartan.Spec.folded_active_cometric_jet_length_bound := by
  intro param sectionMap field site metricBound derivativeBound metricNonneg derivativeNonneg
    metricEstimate derivativeEstimate
  let vec := coordinateDeriv (fun arg : Coords 3 => field (arg 0) (arg 1) (arg 2)) site
  let block := activeCometric param sectionMap site
  let inverse := (tubeMetric (Folded.sectionSlice sectionMap) param (extend site))⁻¹
  have lifted : coordinateDeriv (chartLift field) (extend site) = extend vec := by
    funext axis
    fin_cases axis <;> simp [coordinateDeriv, chartLift, vec, extend, Function.update]
  have restricted : quadratic inverse (extend vec) = quadratic block vec := by
    rw [SlabChristoffelGramRestriction.quadratic_extended]
    change (∑ row, vec row * ∑ col, vec col * block row col) =
      ∑ row, vec row * ∑ col, block row col * vec col
    simp only [mul_comm]
  have entries (row col : Fin 3) : |block row col| ≤ metricBound :=
    (norm_le_pi_norm (block row) col).trans ((norm_le_pi_norm block row).trans metricEstimate)
  have square (axis : Fin 3) : vec axis ^ 2 ≤ derivativeBound ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (vec axis)) derivativeNonneg).2 (derivativeEstimate axis)
  change Real.sqrt (quadratic inverse (coordinateDeriv (chartLift field) (extend site))) ≤ _
  rw [lifted, restricted]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    quadratic block vec ≤ 3 * metricBound * (vec 0 ^ 2 + vec 1 ^ 2 + vec 2 ^ 2) :=
      quadratic_three_bound metricNonneg entries vec
    _ ≤ 3 * metricBound * (derivativeBound ^ 2 + derivativeBound ^ 2 + derivativeBound ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (square 0) (square 1)) (square 2)) (by positivity)
    _ = (3 * Real.sqrt metricBound * derivativeBound) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt metricNonneg]
      ring

end Cartan.Proof
