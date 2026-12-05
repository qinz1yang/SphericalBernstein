import Mathlib

noncomputable section

open scoped Matrix.Norms.L2Operator Matrix
open Matrix Unitary

namespace Cartan.Polar

variable {index : Type*} [Fintype index] [DecidableEq index] [Nonempty index]

def upperEigenvalue (matrix : Matrix index index ℝ) : ℝ := ‖matrix + ‖matrix‖ • 1‖ - ‖matrix‖

theorem lipschitzWith_upperEigenvalue : LipschitzWith 3 (upperEigenvalue (index := index)) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  let unit : Matrix index index ℝ := 1
  have hdiff : ‖(‖first‖ - ‖second‖) • unit‖ = |‖first‖ - ‖second‖| := by
    simp [unit, norm_smul, Real.norm_eq_abs]
  have heq : (first + ‖first‖ • unit) - (second + ‖second‖ • unit) =
      (first - second) + (‖first‖ - ‖second‖) • unit := by rw [sub_smul]; abel
  have hsecond := abs_norm_sub_norm_le first second
  have hfirst := abs_norm_sub_norm_le (first + ‖first‖ • unit) (second + ‖second‖ • unit)
  rw [heq] at hfirst
  have hadd := norm_add_le (first - second) ((‖first‖ - ‖second‖) • unit)
  rw [hdiff] at hadd
  rw [Real.dist_eq, dist_eq_norm]
  change |(‖first + ‖first‖ • unit‖ - ‖first‖) - (‖second + ‖second‖ • unit‖ - ‖second‖)| ≤ (3 : ℝ) * _
  rw [abs_le] at hfirst hsecond ⊢
  constructor <;> linarith [abs_le.mp (show |‖first‖ - ‖second‖| ≤ ‖first - second‖ from abs_norm_sub_norm_le _ _),
    abs_le.mpr hsecond]

theorem upperEigenvalue_diagonal {values : index → ℝ} (largest : index)
    (hlargest : ∀ entry, values entry ≤ values largest) :
    upperEigenvalue (diagonal values) = values largest := by
  have hpos (entry : index) : 0 ≤ values entry + ‖values‖ := by
    have h := norm_le_pi_norm values entry
    rw [Real.norm_eq_abs, abs_le] at h
    linarith
  let shifted := fun entry => values entry + ‖values‖
  have hnorm : ‖shifted‖ = values largest + ‖values‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hpos largest)).2
      intro entry
      simpa [shifted, Real.norm_eq_abs, abs_of_nonneg (hpos entry)] using hlargest entry
    · simpa [shifted, Real.norm_eq_abs, abs_of_nonneg (hpos largest)] using norm_le_pi_norm shifted largest
  have heq : diagonal values + ‖values‖ • (1 : Matrix index index ℝ) = diagonal shifted := by
    ext row col
    by_cases he : row = col <;> simp [shifted, he, Matrix.diagonal, Matrix.one_apply]
  rw [upperEigenvalue, l2_opNorm_diagonal, heq, l2_opNorm_diagonal, hnorm, add_sub_cancel_right]

theorem upperEigenvalue_conj (rotation : unitaryGroup index ℝ) (matrix : Matrix index index ℝ) :
    upperEigenvalue (conjStarAlgAut ℝ _ rotation matrix) = upperEigenvalue matrix := by
  have hn (value : Matrix index index ℝ) : ‖conjStarAlgAut ℝ _ rotation value‖ = ‖value‖ := by
    change ‖((rotation : Matrix index index ℝ) * value) * ((star rotation : unitaryGroup index ℝ) : Matrix index index ℝ)‖ = _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [upperEigenvalue, hn, ← map_one (conjStarAlgAut ℝ _ rotation), ← map_smul, ← map_add, hn]
  rfl

end Cartan.Polar
