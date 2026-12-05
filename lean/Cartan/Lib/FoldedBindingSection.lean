import Cartan.Lib.FoldedBindingAngle
import Cartan.Lib.FoldedBindingFrame

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedBindingSection

open Folded FoldedBindingAngle FoldedBindingFrame FoldedBindingTurn FoldedSlice

def dilate (param : ℝ) (coeff : Vec 4) : Vec 4 := !₂[coeff 0,coeff 1,coeff 2 / √param,coeff 3]

private theorem dilate_eq (beta label param : ℝ) (coeff : Vec 4) :
    meridian beta label (dilate param coeff) = dilate param (meridian beta label coeff) := by
  ext idx; fin_cases idx <;> simp [meridian, dilate, rotateSection] <;> ring

private theorem at_origin (base : FoldedBase) :
    ray base (0,0) = !₂[1,0,1,0] ∧ normal base (0,0) = !₂[0,-3*heightAt base 0,0,1] := by
  simp [ray, normal, cosTurn, tangentExt, squarePos]

def corrected (base : FoldedBase) (angleFactor : ℝ × ℝ → ℝ) (pos : ℝ × ℝ) : Vec 4 :=
  Real.cos (pos.2 * angleFactor pos) • unit pos (ray base pos) +
    Real.sin (pos.2 * angleFactor pos) • unit pos (normal base pos)

private theorem corrected_zero (base : FoldedBase) (angleFactor : ℝ × ℝ → ℝ) :
    corrected base angleFactor (0,0) = !₂[1,0,1,0] := by
  simp [corrected, FoldedBindingFrame.unit, (at_origin base).1, normSq]

private theorem corrected_smooth (base : FoldedBase) {angleFactor : ℝ × ℝ → ℝ}
    (smooth : ContDiffAt ℝ ∞ angleFactor (0,0)) : ContDiffAt ℝ ∞ (corrected base angleFactor) (0,0) := by
  obtain ⟨hr, hn⟩ := smooth_pair base
  have uRay := unit_smooth hr (by norm_num [normSq, (at_origin base).1])
  have uNormal := unit_smooth hn (by norm_num [normSq, (at_origin base).2])
  unfold corrected; fun_prop

private theorem corrected_eq (data : MovingData) (rows : BandRows) (angleFactor : ℝ × ℝ → ℝ) (beta label : ℝ)
    (agrees : sectionAngle data rows (Real.sin beta^2) (Real.sin (3*label)) =
      (parameters beta label).2 * angleFactor (parameters beta label)) :
    meridian beta label (corrected data.base angleFactor (parameters beta label)) = roundSection data rows beta label := by
  let pos := parameters beta label
  have rotated (angle : ℝ) (vec : Vec 4) : direction (rotateSection angle vec) = rotateSection angle (direction vec) := by
    rw [direction, rotate_norm, direction, rotate_smul]
  rw [corrected, meridian_add, meridian_smul, meridian_smul, meridian_unit, meridian_unit, ray_eq, normal_eq,
    rotated, rotated, ← agrees]
  rfl

theorem exists_coefficients (data : MovingData) {param : ℝ} (positive : 0 < param) (rows : BandRows)
    (cap : FoldedCenterPreparation.SmoothCapRows (fittedRows data param) rows) :
    ∃ coeff : ℝ × ℝ → Vec 4, ContDiffAt ℝ ∞ coeff (0,0) ∧ coeff (0,0) = !₂[√param,0,1,0] ∧
      ∀ beta label, 0 ≤ Real.sin beta → native splineScale (Real.sin beta^2) ∈ Icc 0 (clampedKnot 512 14/2) →
        meridian beta label (coeff (parameters beta label)) = dilatedSection param (roundSection data rows) beta label := by
  obtain ⟨ang, smooth, agrees⟩ := exists_smooth_factor data param rows cap
  let scaled := fun pos => dilate param (corrected data.base ang pos)
  have origin : scaled (0,0) = !₂[1,0,(√param)⁻¹,0] := by simp [scaled, dilate, corrected_zero]
  have hp := Real.sqrt_pos.mpr positive
  have hs : ContDiffAt ℝ ∞ scaled (0,0) := by
    have coords := (contDiffAt_piLp 2).mp (corrected_smooth data.base smooth)
    unfold scaled dilate; apply MovingFoldedFrameSmooth.vec4 <;> fun_prop
  refine ⟨fun pos => unit pos (scaled pos), unit_smooth hs (by simp [normSq, origin]; positivity), ?_, ?_⟩
  · ext idx; fin_cases idx <;> simp [FoldedBindingFrame.unit, origin, normSq, Real.sqrt_sq (inv_nonneg.mpr hp.le), hp.ne',
      Real.sqrt_sq_eq_abs, abs_of_pos hp]
  · intro beta label nonneg inside
    rw [meridian_unit, show scaled _ = _ from rfl, dilate_eq, corrected_eq data rows ang beta label (agrees _ _ nonneg inside)]
    rfl

end Cartan.FoldedBindingSection
