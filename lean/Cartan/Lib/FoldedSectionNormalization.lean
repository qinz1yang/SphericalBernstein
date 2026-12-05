import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.FoldedSliceFrame

noncomputable section

open scoped InnerProductSpace

namespace Cartan.FoldedSectionNormalization

open Folded FoldedSlice

theorem roundSection_unit (data : MovingData) (rows : BandRows) (beta label : ℝ)
    (positive : 0 < (baseFactors firstScale secondScale data.base (Real.sin beta ^ 2)
      (Real.sin (3 * label) ^ 2)).2.1) : ‖roundSection data rows beta label‖ = 1 := by
  have normal : baseNormal data.base beta label ≠ 0 := by
    intro zero
    rw [← baseNormal_norm_sq, zero, norm_zero] at positive
    norm_num at positive
  unfold roundSection
  generalize seedAngle _ _ _ _ _ + _ = angle
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [frame_eq, norm_add_sq_real]
  simp [rotate_norm, rotate_inner, direction, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, base_inner, normal, baseRay_ne_zero, sq_abs, add_comm]

end Cartan.FoldedSectionNormalization
