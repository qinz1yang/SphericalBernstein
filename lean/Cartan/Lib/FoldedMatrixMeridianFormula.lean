import Cartan.Lib.FoldedMatrixCoefficients
import Cartan.Lib.FoldedBufferedTube

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedMatrixMeridianFormula

open FoldedMatrixCoefficients

def parameters (beta label : ℝ) : Plane := (Real.sin beta, Real.sin (3 * label))

def raySample (base : FoldedBase) (pos : Plane) (axial : ℝ) : Vec 4 :=
  !₂[pos.1, 0, axial, pos.1 ^ 3 * pos.2 * height base pos]

def normalSample (base : FoldedBase) (pos : Plane) (axial cosine : ℝ) : Vec 4 :=
  !₂[radial pos * pos.2 * meridian base pos, -3 * radial pos * cosine * height base pos,
    axial * pos.1 ^ 3 * pos.2 * axialNormal base pos, tangent base pos]

private theorem norm_four (first second third fourth : ℝ) :
    ‖(!₂[first, second, third, fourth] : Vec 4)‖ = √(first^2 + second^2 + third^2 + fourth^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  congr 1
  norm_num [Fin.sum_univ_succ] <;> ring

theorem raySample_norm (base : FoldedBase) (beta label : ℝ) :
    ‖raySample base (parameters beta label) (Real.cos beta)‖ = √(raySq base (parameters beta label)) := by
  rw [raySample, norm_four, raySq]
  congr 1
  simp only [radial, angular, parameters, zero_pow, add_zero, OfNat.ofNat_ne_zero]
  rw [← Real.sin_sq_add_cos_sq beta]
  ring

private theorem normal_square (radius axial sine cosine height tangent slope : ℝ)
    (hc : axial ^ 2 = 1 - radius ^ 2) (hw : cosine ^ 2 = 1 - sine ^ 2) :
    (radius ^ 2 * sine * (-radius ^ 2 * height * tangent + (1 - radius ^ 2) * slope)) ^ 2 +
      (-3 * radius ^ 2 * cosine * height) ^ 2 +
      (axial * radius ^ 3 * sine * (-height * tangent - slope)) ^ 2 + tangent ^ 2 =
    (1 + (radius ^ 2) ^ 3 * sine ^ 2 * height ^ 2) * tangent ^ 2 +
      (radius ^ 2) ^ 2 * ((1 - radius ^ 2) * sine ^ 2 * slope ^ 2 + 9 * (1 - sine ^ 2) * height ^ 2) := by
  simp only [mul_pow]
  rw [hc, hw]
  ring

theorem normalSample_norm (base : FoldedBase) (beta label : ℝ) :
    ‖normalSample base (parameters beta label) (Real.cos beta) (Real.cos (3 * label))‖ =
      √(normalSq base (parameters beta label)) := by
  rw [normalSample, norm_four]
  congr 1
  exact normal_square _ _ _ _ _ _ _ (by change Real.cos beta ^ 2 = 1 - Real.sin beta ^ 2
                                        linarith [Real.sin_sq_add_cos_sq beta])
    (by change Real.cos (3 * label) ^ 2 = 1 - Real.sin (3 * label) ^ 2
        linarith [Real.sin_sq_add_cos_sq (3 * label)])

theorem normalSq_positive (data : MovingData) {param : ℝ} (buffer : Folded.BufferedTube data param)
    {beta label : ℝ} (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    0 < normalSq data.base (parameters beta label) := by
  have hr : Real.sin beta ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq beta, sq_nonneg (Real.cos beta)]⟩
  have hh := (buffer.radial |label| ⟨abs_nonneg _, abs_le.mpr hl⟩ _ hr).1
  rw [show Real.sin (3 * |label|) ^ 2 = Real.sin (3 * label) ^ 2 by
    rcases le_total 0 label with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, neg_sq]] at hh
  exact hh

private theorem before_turn (data : MovingData) (rows : Folded.BandRows) (beta label : ℝ) :
    let pos := parameters beta label
    let cosine := Real.cos (3 * label)
    let angle := label + Real.arctan (pos.2 * cosine * turn data.base pos)
    Folded.roundSection data rows beta label = !₂[
      Real.cos angle * along data rows pos - Real.sin angle * (cosine * across data rows pos),
      Real.sin angle * along data rows pos + Real.cos angle * (cosine * across data rows pos),
      Real.cos beta * axialCoeff data rows pos, heightCoeff data rows pos] := by
  let pos := parameters beta label
  let cosine := Real.cos (3 * label)
  let angle := label + Real.arctan (pos.2 * cosine * turn data.base pos)
  let ray := raySample data.base pos (Real.cos beta)
  let normal := normalSample data.base pos (Real.cos beta) cosine
  change Real.cos (rowAngle data rows pos) • rotateSection angle (‖ray‖⁻¹ • ray) +
    Real.sin (rowAngle data rows pos) • rotateSection angle (‖normal‖⁻¹ • normal) = _
  have rayLen : ‖ray‖ = √(raySq data.base pos) := raySample_norm _ _ _
  have normalLen : ‖normal‖ = √(normalSq data.base pos) := normalSample_norm _ _ _
  rw [rayLen, normalLen]
  apply PiLp.ext
  intro slot
  fin_cases slot <;>
    simp [rotateSection, ray, normal, raySample, normalSample, along, across, axialCoeff,
      heightCoeff, rayWeight, normalWeight, pos, cosine, angle] <;> ring

private theorem rotate_pair (label sine cosine turnVal alongVal acrossVal : ℝ)
    (hw : cosine ^ 2 = 1 - sine ^ 2) :
    let angle := label + Real.arctan (sine * cosine * turnVal)
    let factor := (√(1 + sine ^ 2 * (1 - sine ^ 2) * turnVal ^ 2))⁻¹
    let first := (alongVal - sine * (1 - sine ^ 2) * turnVal * acrossVal) * factor
    let second := (sine * turnVal * alongVal + acrossVal) * factor
    (Real.cos angle * alongVal - Real.sin angle * (cosine * acrossVal) =
      Real.cos label * first - Real.sin label * cosine * second) ∧
    (Real.sin angle * alongVal + Real.cos angle * (cosine * acrossVal) =
      Real.sin label * first + Real.cos label * cosine * second) := by
  dsimp only
  rw [← hw, Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan,
    show (sine * cosine * turnVal) ^ 2 = sine ^ 2 * cosine ^ 2 * turnVal ^ 2 by ring]
  constructor <;> ring

theorem roundSection_formula (data : MovingData) (rows : Folded.BandRows) (beta label : ℝ) :
    let pos := parameters beta label
    Folded.roundSection data rows beta label = !₂[
      Real.cos label * radialCoeff data rows pos - Real.sin label * Real.cos (3 * label) * transverseCoeff data rows pos,
      Real.sin label * radialCoeff data rows pos + Real.cos label * Real.cos (3 * label) * transverseCoeff data rows pos,
      Real.cos beta * axialCoeff data rows pos, heightCoeff data rows pos] := by
  let pos := parameters beta label
  have pair := rotate_pair label pos.2 (Real.cos (3 * label)) (turn data.base pos) (along data rows pos)
    (across data rows pos) (show Real.cos (3 * label) ^ 2 = 1 - pos.2 ^ 2 by
      change _ = 1 - Real.sin (3 * label) ^ 2; linarith [Real.sin_sq_add_cos_sq (3 * label)])
  dsimp only
  rw [before_turn]
  apply PiLp.ext
  intro slot
  fin_cases slot
  · exact pair.1
  · exact pair.2
  · rfl
  · rfl

end Cartan.FoldedMatrixMeridianFormula
