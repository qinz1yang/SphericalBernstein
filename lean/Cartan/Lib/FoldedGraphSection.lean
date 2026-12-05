import Cartan.Lib.FoldedReflectionBinding
import Cartan.Lib.FoldedSliceFrame
import Cartan.Lib.FoldedBufferedTube

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedGraphSection

open Folded FoldedSlice

abbrev physical (data : MovingData) (rows : BandRows) (param : ℝ) :=
  dilatedSection param (roundSection data rows)

private theorem round_unit (data : MovingData) (rows : BandRows) {param : ℝ}
    (tube : BufferedTube data param) (beta label : ℝ)
    (member : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    ‖roundSection data rows beta label‖ = 1 := by
  have sqMember : Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]⟩
  have positive := (tube.radial |label| ⟨abs_nonneg _, abs_le.mpr member⟩ _ sqMember).1
  have squares : Real.sin (3 * |label|) ^ 2 = Real.sin (3 * label) ^ 2 := by
    rcases le_total 0 label with nonneg | nonpos
    · rw [abs_of_nonneg nonneg]
    · rw [abs_of_nonpos nonpos, mul_neg, Real.sin_neg, neg_sq]
  rw [squares, ← baseNormal_norm_sq] at positive
  have normalNZ : baseNormal data.base beta label ≠ 0 := by
    intro zeroEq
    simpa [zeroEq] using positive
  have combo (angle : ℝ) :
      ‖Real.cos angle • (foldedFrame firstScale secondScale data.base beta label).1 +
        Real.sin angle • (foldedFrame firstScale secondScale data.base beta label).2‖ ^ 2 = 1 := by
    rw [frame_eq, norm_add_sq_real]
    simp [rotate_norm, rotate_inner, direction, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), base_inner, normalNZ, baseRay_ne_zero,
      sq_abs, add_comm, Real.sin_sq_add_cos_sq, mul_pow]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact combo _

theorem physical_unit (data : MovingData) (rows : BandRows) {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (beta label : ℝ)
    (member : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    ‖physical data rows param beta label‖ = 1 := by
  let point := roundSection data rows beta label
  let scaled : Vec 4 := !₂[point 0, point 1, point 2 / √param, point 3]
  have nz : scaled ≠ 0 := by
    intro zeroEq
    have slot (index : Fin 4) := congrArg (fun vec : Vec 4 => vec index) zeroEq
    have bad : point = 0 := by
      ext index
      fin_cases index
      · exact slot 0
      · exact slot 1
      · simpa [scaled, (Real.sqrt_pos.mpr positive).ne'] using slot 2
      · exact slot 3
    have unit : ‖point‖ = 1 := round_unit data rows tube beta label member
    simpa [bad] using unit
  change ‖direction scaled‖ = 1
  simp [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), nz]

theorem binding (data : MovingData) (rows : BandRows) {param : ℝ} (positive : 0 < param)
    (label : ℝ) : physical data rows param 0 label = FoldedReflectionBinding.axialSample := by
  have same : roundSection data rows 0 label = roundSection data rows 0 0 := by
    ext index
    fin_cases index <;> simp [roundSection, foldedFrame, seedAngle, native, rotateSection]
  rw [← FoldedReflectionBinding.dilated_binding data rows positive]
  unfold physical dilatedSection
  rw [same]

theorem collapsed_axis (data : MovingData) (rows : BandRows) (param beta label : ℝ)
    (zeroEq : Real.cos beta = 0) : physical data rows param beta label 2 = 0 := by
  have vanish : roundSection data rows beta label 2 = 0 := by
    simp [roundSection, frame_eq, rotateSection, direction, baseRay, baseNormal, rayVec, normalVec, zeroEq]
  simp [physical, dilatedSection, direction, vanish]

private def Along (label : ℝ) (point : Vec 4) :=
  ∃ scale : ℝ, point 0 = scale * Real.cos label ∧ point 1 = scale * Real.sin label

private theorem rotated_along (label : ℝ) (point : Vec 4) (zeroEq : point 1 = 0) :
    Along label (rotateSection label (direction point)) := by
  refine ⟨‖point‖⁻¹ * point 0, ?_, ?_⟩ <;>
    simp [rotateSection, direction, zeroEq] <;> ring

private theorem combination_along {label : ℝ} {left right : Vec 4} (hl : Along label left)
    (hr : Along label right) (first second : ℝ) : Along label (first • left + second • right) := by
  obtain ⟨ls, lx, ly⟩ := hl
  obtain ⟨rs, rx, ry⟩ := hr
  refine ⟨first * ls + second * rs, ?_, ?_⟩ <;> simp [lx, ly, rx, ry] <;> ring

theorem wall (data : MovingData) (rows : BandRows) (param beta label : ℝ)
    (wallEq : Real.cos (3 * label) = 0) :
    ∃ scale : ℝ, physical data rows param beta label 0 = scale * Real.cos label ∧
      physical data rows param beta label 1 = scale * Real.sin label := by
  have turnEq : rotAngle data.base beta label = label := by simp [rotAngle, wallEq]
  have ray := rotated_along label (baseRay data.base beta label) rfl
  have normal := rotated_along label (baseNormal data.base beta label)
    (by simp [baseNormal, normalVec, wallEq])
  have center : Along label (roundSection data rows beta label) := by
    unfold roundSection
    rw [frame_eq, turnEq]
    exact combination_along ray normal _ _
  obtain ⟨scale, hx, hy⟩ := center
  let point := roundSection data rows beta label
  let factor := ‖(!₂[point 0, point 1, point 2 / √param, point 3] : Vec 4)‖⁻¹
  refine ⟨factor * scale, ?_, ?_⟩
  · change factor * point 0 = _
    rw [show point 0 = _ from hx, mul_assoc]
  · change factor * point 1 = _
    rw [show point 1 = _ from hy, mul_assoc]

end Cartan.FoldedGraphSection
