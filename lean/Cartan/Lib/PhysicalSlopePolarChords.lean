import Cartan.Lib.PhysicalChamberOrbitChords

noncomputable section

namespace Cartan.PhysicalSlopePolarChords

open PhysicalChamberOrbitChords Real

private theorem angle_square {angle : ℝ} (bound : |angle| ≤ π) :
    angle ^ 2 ≤ 16 * sin (angle / 2) ^ 2 := by
  have positiveCase (value : ℝ) (pos : 0 ≤ value) (small : value ≤ π) :
      value ^ 2 ≤ 16 * sin (value / 2) ^ 2 := by
    have half := Real.mul_le_sin (show 0 ≤ value / 2 by linarith) (show value / 2 ≤ π / 2 by linarith)
    have positive := Real.pi_pos
    have lhs : 2 / π * (value / 2) = value / π := by ring
    rw [lhs, div_le_iff₀ positive] at half
    have sine := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ value / 2 by linarith) (by linarith)
    have linear : value ≤ 4 * sin (value / 2) := half.trans (by nlinarith [mul_nonneg sine (sub_nonneg.mpr Real.pi_lt_four.le)])
    have sq := pow_le_pow_left₀ pos linear 2
    nlinarith only [sq]
  rcases le_total 0 angle with pos | neg
  · exact positiveCase angle pos (by simpa [abs_of_nonneg pos] using bound)
  · simpa only [neg_div, Real.sin_neg, neg_sq] using positiveCase (-angle) (neg_nonneg.mpr neg)
      (by simpa [abs_of_nonpos neg] using bound)

private theorem chord_square (beta label otherBeta otherLabel : ℝ) :
    dist (reference (beta, label)) (reference (otherBeta, otherLabel)) ^ 2 =
      4 * sin ((beta - otherBeta) / 2) ^ 2 +
      4 * sin beta * sin otherBeta * sin ((label - otherLabel) / 2) ^ 2 := by
  have half (first second : ℝ) : 2 * sin ((first - second) / 2) ^ 2 =
      1 - (cos first * cos second + sin first * sin second) := by
    rw [← Real.cos_sub, ← show 2 * ((first - second) / 2) = first - second by ring,
      Real.cos_two_mul_eq_one_sub]
    ring
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [reference, Fin.sum_univ_succ]
  linear_combination sin beta ^ 2 * Real.sin_sq_add_cos_sq label +
    sin otherBeta ^ 2 * Real.sin_sq_add_cos_sq otherLabel +
    Real.sin_sq_add_cos_sq beta + Real.sin_sq_add_cos_sq otherBeta -
    2 * half beta otherBeta - 2 * sin beta * sin otherBeta * half label otherLabel

theorem polar_chord_controls {first second : ℝ × ℝ} (member : first ∈ box) (other : second ∈ box) :
    |first.1 - second.1| ≤ 2 * dist (reference first) (reference second) ∧
    min (sin first.1) (sin second.1) * |first.2 - second.2| ≤ 2 * dist (reference first) (reference second) := by
  obtain ⟨beta, label⟩ := first
  obtain ⟨otherBeta, otherLabel⟩ := second
  obtain ⟨⟨betaLo, betaHi⟩, ⟨labelLo, labelHi⟩⟩ := member
  obtain ⟨⟨otherLo, otherHi⟩, ⟨angleLo, angleHi⟩⟩ := other
  change 0 ≤ beta at betaLo
  change beta ≤ π / 2 at betaHi
  change 0 ≤ otherBeta at otherLo
  change otherBeta ≤ π / 2 at otherHi
  change -(π / 6) ≤ label at labelLo
  change label ≤ π / 6 at labelHi
  change -(π / 6) ≤ otherLabel at angleLo
  change otherLabel ≤ π / 6 at angleHi
  dsimp only
  have pos := Real.sin_nonneg_of_nonneg_of_le_pi betaLo (by linarith [Real.pi_pos])
  have otherPos := Real.sin_nonneg_of_nonneg_of_le_pi otherLo (by linarith [Real.pi_pos])
  have radial := angle_square (angle := beta - otherBeta) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have angular := angle_square (angle := label - otherLabel) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have product := mul_nonneg pos otherPos
  have lesser := le_min pos otherPos
  have minBound : min (sin beta) (sin otherBeta) ^ 2 ≤ sin beta * sin otherBeta := by
    rw [sq]; exact mul_le_mul (min_le_left ..) (min_le_right ..) lesser pos
  have chord := chord_square beta label otherBeta otherLabel
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [radial, chord, mul_nonneg product (sq_nonneg (sin ((label - otherLabel) / 2)))]
  · apply (sq_le_sq₀ (mul_nonneg lesser (abs_nonneg _)) (by positivity)).mp
    rw [mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right minBound (sq_nonneg (label - otherLabel)),
      mul_le_mul_of_nonneg_left angular product, chord, sq_nonneg (sin ((beta - otherBeta) / 2))]

end Cartan.PhysicalSlopePolarChords
