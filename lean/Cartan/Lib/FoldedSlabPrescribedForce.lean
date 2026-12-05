import Cartan.Lib.FoldedContactNormalVariation

noncomputable section

namespace Cartan.FoldedSlabPrescribedForce

open FoldedAngularSpliceAssembly FoldedContactNormalVariation SharpContinuation

def frozenForce (dim : ℕ) (sectionMap : Field (Vec 4)) (logq label angle : ℝ) : ℝ :=
  parallelWeight (parameter dim) sectionMap logq label 0 * graphTrace dim sectionMap 0 logq label /
    ratio (parameter dim) sectionMap logq label angle

theorem weight_eq_center_mul_ratio (param : ℝ) (sectionMap : Field (Vec 4)) (logq label angle : ℝ) :
    parallelWeight param sectionMap logq label angle =
      parallelWeight param sectionMap logq label 0 * ratio param sectionMap logq label angle := by
  simp [parallelWeight, ratio]

theorem bound_of_volume_balance {mean jacobian time error center allowance bound : ℝ}
    (balance : jacobian * mean = (1 - time) * (error + center)) (inTime : time ∈ Set.Icc (0 : ℝ) 1)
    (lower : 1 / 2 ≤ jacobian) (errorBound : |error| ≤ allowance) (centerBound : |center / jacobian| ≤ bound) :
    |mean| ≤ 2 * allowance + bound := by
  have positive : 0 < jacobian := lt_of_lt_of_le (by norm_num) lower
  have value : mean = (1 - time) * ((error + center) / jacobian) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff positive.ne').2 ((mul_comm mean jacobian).trans balance)
  have factor : |1 - time| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr inTime.2)]
    linarith [inTime.1]
  have quotBound : |error / jacobian| ≤ 2 * allowance := by
    rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
    calc
      |error| ≤ allowance := errorBound
      _ = 2 * allowance * (1 / 2) := by ring
      _ ≤ 2 * allowance * jacobian := mul_le_mul_of_nonneg_left lower (by linarith [abs_nonneg error])
  rw [value, add_div, abs_mul]
  calc
    _ ≤ 1 * |error / jacobian + center / jacobian| := mul_le_mul_of_nonneg_right factor (abs_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using (abs_add_le _ _).trans (add_le_add quotBound centerBound)

end Cartan.FoldedSlabPrescribedForce
