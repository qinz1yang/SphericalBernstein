import Cartan.Lib.FoldedGraphSpectrum
import Cartan.Lib.FoldedGraphStabilizer

noncomputable section

namespace Cartan.FoldedBaseTurnDiscriminant

open Real FoldedGraphDiagonal

def turned (label turn : ℝ) :=
  label + arctan (sin (3 * label) * cos (3 * label) * turn)

def multiplier (square turn : ℝ) :=
  1 - 3 * square * turn + square * (1 - square) * turn ^ 2 * (square * turn - 3)

theorem triple_cosine (label turn : ℝ) :
    cos (3 * turned label turn) = cos (3 * label) * multiplier (sin (3 * label) ^ 2) turn *
      cos (arctan (sin (3 * label) * cos (3 * label) * turn)) ^ 3 := by
  let sine := sin (3 * label)
  let cosine := cos (3 * label)
  let shift := arctan (sine * cosine * turn)
  have shifted : sin shift = sine * cosine * turn * cos shift := by
    simp only [shift, sin_arctan, cos_arctan, div_eq_mul_inv, one_mul]
  have tripleCos : cos (3 * shift) = cos shift ^ 3 - 3 * cos shift * sin shift ^ 2 := by
    rw [cos_three_mul]
    linear_combination 3 * cos shift * sin_sq_add_cos_sq shift
  have tripleSin : sin (3 * shift) = 3 * sin shift * cos shift ^ 2 - sin shift ^ 3 := by
    rw [sin_three_mul]
    linear_combination -3 * sin shift * sin_sq_add_cos_sq shift
  have square : cosine ^ 2 = 1 - sine ^ 2 := by
    linarith only [sin_sq_add_cos_sq (3 * label)]
  change cos (3 * (label + shift)) = cosine * multiplier (sine ^ 2) turn * cos shift ^ 3
  calc
    _ = cosine * (1 - 3 * sine ^ 2 * turn + sine ^ 2 * cosine ^ 2 * turn ^ 2 *
        (sine ^ 2 * turn - 3)) * cos shift ^ 3 := by
      rw [mul_add, cos_add, tripleCos, tripleSin, shifted]
      change cosine * _ - sine * _ = _
      ring
    _ = _ := by rw [square, multiplier]

theorem recover_circle {label turn : ℝ} (first second : Rotation)
    (positive : 0 < multiplier (sin (3 * label) ^ 2) turn)
    (same : conjugate first (circle (turned label turn)) =
      conjugate second (circle (turned label turn))) :
    conjugate first (circle label) = conjugate second (circle label) := by
  by_cases wall : cos (3 * label) = 0
  · simpa only [turned, wall, mul_zero, zero_mul, arctan_zero, add_zero] using same
  · have regular : cos (3 * turned label turn) ≠ 0 := by
      rw [triple_cosine]
      exact mul_ne_zero (mul_ne_zero wall positive.ne') (pow_ne_zero 3 (cos_arctan_pos _).ne')
    exact FoldedGraphStabilizer.transport_plane first second
      (FoldedGraphSpectrum.simple_circle regular) same _ _

end Cartan.FoldedBaseTurnDiscriminant
