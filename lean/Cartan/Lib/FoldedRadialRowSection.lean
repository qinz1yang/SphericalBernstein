import Cartan.Lib.FoldedRadialRowModel
import Cartan.Lib.FoldedSliceFrame

noncomputable section

open Set

namespace Cartan.FoldedRadialRowSection

open Folded FoldedSlice FoldedRadialRowModel FoldedSquareTube

abbrev axial (data : MovingData) (rows : BandRows) (label radial : ℝ) :=
  roundSection data rows (Real.arcsin (√radial)) label 2

theorem axial_eq (data : MovingData) (rows : BandRows) (label : ℝ) {radial : ℝ}
    (hr : radial ∈ Icc (0 : ℝ) 1) :
    axial data rows label radial = √(1-radial) * scale data (rowState rows radial label) := by
  let beta := Real.arcsin (√radial)
  have sr : Real.sin beta = √radial := Real.sin_arcsin
    (by linarith [Real.sqrt_nonneg radial]) (by nlinarith [Real.sq_sqrt hr.1, hr.2])
  have ss : Real.sin beta ^ 2 = radial := sr ▸ Real.sq_sqrt hr.1
  have cr : Real.cos beta = √(1-radial) := by simp [beta, Real.cos_arcsin, Real.sq_sqrt hr.1]
  have rayNorm := congrArg Real.sqrt (baseRay_norm_sq data.base beta label)
  have normalNorm := congrArg Real.sqrt (baseNormal_norm_sq data.base beta label)
  rw [Real.sqrt_sq (norm_nonneg _)] at rayNorm normalNorm
  change (Real.cos (angle data (rowState rows (Real.sin beta ^ 2) label)) •
    (foldedFrame firstScale secondScale data.base beta label).1 +
    Real.sin (angle data (rowState rows (Real.sin beta ^ 2) label)) •
    (foldedFrame firstScale secondScale data.base beta label).2) 2 = _
  rw [frame_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotateSection, Matrix.cons_val,
    direction, rayNorm, normalNorm]
  change _ * ((Real.sqrt _)⁻¹ * Real.cos beta) + _ * ((Real.sqrt _)⁻¹ * (Real.cos beta * Real.sin beta ^ 3 *
    Real.sin (3 * label) * (-heightAt _ (Real.sin beta ^ 2) * tangentAt _ (Real.sin beta ^ 2) _ -
      slopeAt _ (Real.sin beta ^ 2) _))) = _
  simp only [ss]
  simp only [sr, cr, scale, rowState]
  change _ = _ * (_ / _ + _ * _ * _ * (-heightAt _ _ * tangentAt _ _ _ - slopeAt _ _ _) / _)
  ring

theorem axial_sq_eq (data : MovingData) (rows : BandRows) (label : ℝ) {radial : ℝ}
    (hr : radial ∈ Icc (0 : ℝ) 1) :
    axial data rows label radial ^ 2 = square data (rowState rows radial label) := by
  rw [axial_eq data rows label hr, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.2)]
  rfl

theorem fitted_angle (data : MovingData) (param radial label : ℝ) :
    angle data (rowState (fittedRows data param) radial label) =
      (normalAngle data.seed data.profile param radial (Real.sin (3 * label))).re := by
  simp only [angle, rowState, fittedRows, normalAngle, fitControl_real,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_re]

theorem fitted_scale (data : MovingData) (param radial label : ℝ) :
    scale data (rowState (fittedRows data param) radial label) = axialScale data param radial label := by
  unfold scale axialScale
  rw [fitted_angle]
  rfl

theorem fitted_square (data : MovingData) (param radial label : ℝ) :
    square data (rowState (fittedRows data param) radial label) = targetSq data param radial label := by
  unfold square targetSq
  rw [fitted_scale]
  rfl

theorem signed_bounds {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {label radial : ℝ} (hl : label ∈ labels) (hr : radial ∈ Icc (0 : ℝ) 1) :
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label)^2)).2.1 ∧
    0 < axialScale data param radial label ∧
    derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial < 0 := by
  by_cases pos : 0 ≤ label
  · exact tube.radial label ⟨pos, hl.2⟩ radial hr
  have negLabel : -label ∈ Icc (0 : ℝ) (Real.pi / 6) := ⟨by linarith, by linarith [hl.1]⟩
  obtain ⟨hn, ha, hd⟩ := tube.radial (-label) negLabel radial hr
  have mirror (arg : ℝ) : axialScale data param arg (-label) = axialScale data param arg label := by
    simp [axialScale, normalAngle_neg]
  exact ⟨by simpa using hn, (mirror radial) ▸ ha, by simpa only [targetSq, mirror] using hd⟩

theorem descent_of_scale_square (data : MovingData) (rows : BandRows)
    (positive : ∀ label ∈ labels, ∀ radial ∈ Ioo (0 : ℝ) 1, 0 < scale data (rowState rows radial label))
    (decreasing : ∀ label ∈ labels, ∀ radial ∈ Icc (0 : ℝ) 1,
      derivWithin (fun arg => square data (rowState rows arg label)) (Icc 0 1) radial < 0) :
    RadialDescent (roundSection data rows) := by
  intro label hl
  change axial data rows label 0 = 1 ∧ axial data rows label 1 = 0 ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [axial_eq data rows label (left_mem_Icc.mpr zero_le_one)]
    simp [scale, angle, rowState, seedAngle, native, baseFactors]
  · rw [axial_eq data rows label (right_mem_Icc.mpr zero_le_one)]
    simp
  · intro radial hr
    change 0 < axial data rows label radial
    rw [axial_eq data rows label ⟨hr.1.le, hr.2.le⟩]
    exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hr.2)) (positive label hl radial hr)
  · intro radial hr
    have agree : EqOn (fun arg => axial data rows label arg ^ 2)
        (fun arg => square data (rowState rows arg label)) (Icc 0 1) := fun _ mem => axial_sq_eq data rows label mem
    exact (derivWithin_congr agree (agree hr)).trans_lt (decreasing label hl radial hr)

theorem fitted_descent {data : MovingData} {param : ℝ} (tube : BufferedTube data param) :
    RadialDescent (roundSection data (fittedRows data param)) := by
  apply descent_of_scale_square
  · intro label hl radial hr
    rw [fitted_scale]
    exact (signed_bounds tube hl ⟨hr.1.le, hr.2.le⟩).2.1
  · intro label hl radial hr
    simpa only [fitted_square] using (signed_bounds tube hl hr).2.2

end Cartan.FoldedRadialRowSection
