import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

noncomputable section

open scoped NNReal

namespace Cartan.Spectral

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [CompleteSpace Energy]

local notation "Op" => Energy →L[ℝ] Energy

theorem unit_with_inverse_bound_of_gap (operator : Op) (adjoint : IsSelfAdjoint operator)
    {gap : ℝ} (positive : 0 < gap)
    (excluded : Disjoint (spectrum ℝ operator) (Set.Ioo (-gap) gap)) :
    ∃ unit : Opˣ, (unit : Op) = operator ∧ ‖(↑unit⁻¹ : Op)‖ ≤ 1 / gap := by
  have unit_exists : IsUnit operator := spectrum.isUnit_of_zero_notMem ℝ fun mem =>
    Set.disjoint_left.mp excluded mem ⟨neg_lt_zero.mpr positive, positive⟩
  obtain ⟨unit, rfl⟩ := unit_exists
  refine ⟨unit, rfl, ?_⟩
  have symm_inv : IsSelfAdjoint (↑unit⁻¹ : Op) := by
    simpa only [Ring.inverse_unit] using adjoint.ringInverse
  let bound : ℝ≥0 := ⟨1 / gap, by positivity⟩
  change (‖(↑unit⁻¹ : Op)‖₊ : ℝ) ≤ (bound : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply ENNReal.coe_le_coe.mp
  rw [← ContinuousLinearMap.spectralRadius_eq_nnnorm _ symm_inv, spectralRadius_eq_of_unital]
  refine iSup₂_le fun value mem => ENNReal.coe_le_coe.mpr ?_
  change |value| ≤ 1 / gap
  by_contra! too_large
  have abs_pos : 0 < |value| := lt_trans (by positivity : 0 < 1 / gap) too_large
  have inv_small : |value⁻¹| < gap := by
    rw [abs_inv, inv_lt_comm₀ abs_pos positive]
    simpa only [one_div] using too_large
  exact Set.disjoint_left.mp excluded (spectrum.inv₀_mem mem) (abs_lt.mp inv_small)

theorem gap_of_norm_perturbation (original perturbed : Op) {gap : ℝ}
    (adjoint : IsSelfAdjoint original) (positive : 0 < gap)
    (excluded : Disjoint (spectrum ℝ original) (Set.Ioo (-gap) gap))
    (small : ‖perturbed - original‖ < gap) :
    Disjoint (spectrum ℝ perturbed) (Set.Ioo (-(gap - ‖perturbed - original‖))
      (gap - ‖perturbed - original‖)) := by
  nontriviality Energy
  obtain ⟨unit, rfl, bound⟩ := unit_with_inverse_bound_of_gap original adjoint positive excluded
  apply Set.disjoint_left.mpr
  intro value mem inside
  have scalar_norm : ‖algebraMap ℝ Op value‖ ≤ |value| := by
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg value)).trans_eq
      (mul_one _)
  have dist_lt : ‖(perturbed - algebraMap ℝ Op value) - unit‖ < gap := by
    rw [sub_right_comm]
    linarith [norm_sub_le (perturbed - (unit : Op)) (algebraMap ℝ Op value), abs_lt.mpr inside]
  have gap_le : gap ≤ ‖(↑unit⁻¹ : Op)‖⁻¹ := by
    rw [le_inv_comm₀ positive (Units.norm_pos unit⁻¹)]
    simpa only [one_div] using bound
  have invertible := (unit.ofNearby (perturbed - algebraMap ℝ Op value)
    (dist_lt.trans_le gap_le)).isUnit
  exact spectrum.mem_iff.mp mem (IsUnit.sub_iff.mp invertible)

theorem lower_norm_of_inverse_bound {unit : Opˣ} {gap : ℝ} (positive : 0 < gap)
    (bound : ‖(↑unit⁻¹ : Op)‖ ≤ 1 / gap) (vector : Energy) :
    gap * ‖vector‖ ≤ ‖(unit : Op) vector‖ := by
  have cancel : (↑unit⁻¹ : Op) ((unit : Op) vector) = vector := by
    change ((↑unit⁻¹ : Op) * (unit : Op)) vector = vector
    simp
  have estimate := ((↑unit⁻¹ : Op).le_opNorm ((unit : Op) vector)).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [cancel] at estimate
  field_simp [positive.ne'] at estimate
  linarith

end Cartan.Spectral
