import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.FoldedSliceFrame

noncomputable section

namespace Cartan.FoldedMeridianUndilation

open Set Folded FoldedSlice
open scoped InnerProductSpace

theorem roundSection_unit (data : MovingData) (rows : BandRows) {param beta label : ℝ}
    (tube : BufferedTube data param) (valid : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    ‖roundSection data rows beta label‖ = 1 := by
  have labelMem : |label| ∈ Icc (0 : ℝ) (Real.pi / 6) := ⟨abs_nonneg _, abs_le.mpr valid⟩
  have radialMem : Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by linarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]⟩
  have eq : Real.sin (3 * |label|) ^ 2 = Real.sin (3 * label) ^ 2 := by
    rcases le_total 0 label with pos | neg
    · rw [abs_of_nonneg pos]
    · rw [abs_of_nonpos neg, mul_neg, Real.sin_neg, neg_sq]
  have pos := (tube.radial _ labelMem _ radialMem).1
  rw [eq, ← baseNormal_norm_sq] at pos
  have ne : baseNormal data.base beta label ≠ 0 := by
    intro hz
    simp [hz] at pos
  have combo (angle : ℝ) :
      ‖Real.cos angle • (foldedFrame firstScale secondScale data.base beta label).1 +
        Real.sin angle • (foldedFrame firstScale secondScale data.base beta label).2‖ ^ 2 = 1 := by
    rw [frame_eq, norm_add_sq_real]
    simp [rotate_norm, rotate_inner, direction, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, base_inner, ne, baseRay_ne_zero, sq_abs, add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by unfold roundSection; simpa only [one_pow] using combo _)

def stretch (scale : ℝ) (point : Vec 4) : Vec 4 :=
  !₂[point 0, point 1, scale * point 2, point 3]

def physical (param : ℝ) (point : Vec 4) := direction (stretch (√param)⁻¹ point)

theorem physical_eq (sectionMap : Field (Vec 4)) (param beta label : ℝ) :
    dilatedSection param sectionMap beta label = physical param (sectionMap beta label) := by
  simp only [dilatedSection, physical, stretch, div_eq_inv_mul]

theorem stretch_smul (scale weight : ℝ) (point : Vec 4) :
    stretch scale (weight • point) = weight • stretch scale point := by
  ext index
  fin_cases index <;> simp [stretch, PiLp.smul_apply] <;> ring

theorem undo_stretch {param : ℝ} (pos : 0 < param) (point : Vec 4) :
    stretch (√param) (stretch (√param)⁻¹ point) = point := by
  ext index
  fin_cases index <;> simp [stretch, (Real.sqrt_pos.mpr pos).ne']

theorem stretch_ne_zero {param : ℝ} (pos : 0 < param) {point : Vec 4} (unit : ‖point‖ = 1) :
    stretch (√param)⁻¹ point ≠ 0 := by
  intro eq
  have back := undo_stretch pos point
  rw [eq] at back
  have zero : stretch (√param) 0 = 0 := by ext index; fin_cases index <;> simp [stretch]
  simp [← back, zero] at unit

theorem recover {param : ℝ} (pos : 0 < param) {point : Vec 4} (unit : ‖point‖ = 1) :
    direction (stretch (√param) (physical param point)) = point := by
  let weight := ‖stretch (√param)⁻¹ point‖⁻¹
  have weightPos : 0 < weight := inv_pos.mpr (norm_pos_iff.mpr (stretch_ne_zero pos unit))
  change direction (stretch (√param) (weight • stretch (√param)⁻¹ point)) = point
  rw [stretch_smul, undo_stretch pos, direction, norm_smul, Real.norm_eq_abs,
    abs_of_pos weightPos, unit, mul_one, smul_smul, inv_mul_cancel₀ weightPos.ne', one_smul]

theorem physical_axial {param : ℝ} (pos : 0 < param) {point : Vec 4} (unit : ‖point‖ = 1) :
    ∃ weight : ℝ, 0 < weight ∧ physical param point 2 = weight * point 2 := by
  refine ⟨‖stretch (√param)⁻¹ point‖⁻¹ * (√param)⁻¹,
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr (stretch_ne_zero pos unit)))
      (inv_pos.mpr (Real.sqrt_pos.mpr pos)), ?_⟩
  exact (mul_assoc _ _ _).symm

end Cartan.FoldedMeridianUndilation
