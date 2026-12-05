import Cartan.Defs

namespace Cartan.ClampedKnotGeometry

noncomputable section

private def angle (index : ℕ) : ℝ := (index : ℝ) * Real.pi / 512

private theorem angle_nonneg (index : ℕ) : 0 ≤ angle index := by
  unfold angle
  positivity

private theorem angle_le_pi {index : ℕ} (h : index ≤ 512) : angle index ≤ Real.pi := by
  have hc : (index : ℝ) ≤ 512 := by exact_mod_cast h
  unfold angle
  apply (div_le_iff₀ (by norm_num)).2
  nlinarith [mul_le_mul_of_nonneg_right hc Real.pi_pos.le]

private theorem angle_strictMono : StrictMono angle := by
  intro left right h
  dsimp [angle]
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos

private theorem strict_step {left right : ℕ}
    (h : min 512 (left - 13) < min 512 (right - 13)) :
    clampedKnot 512 left < clampedKnot 512 right := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _) (angle_le_pi (min_le_left _ _))
    (angle_strictMono h)
  change (1 - Real.cos (angle _)) / 2 < (1 - Real.cos (angle _)) / 2
  linarith

theorem monotone : Monotone (clampedKnot 512) := by
  intro left right h
  by_cases he : min 512 (left - 13) = min 512 (right - 13)
  · simp [clampedKnot, he]
  · exact (strict_step (by omega)).le

theorem simple {knot : ℕ} (hl : 14 ≤ knot) (hr : knot ≤ 524) :
    ∀ index, index ≠ knot → clampedKnot 512 index ≠ clampedKnot 512 knot := by
  intro index hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact (strict_step (left := index) (right := knot) (by omega)).ne
  · exact (strict_step (left := knot) (right := index) (by omega)).ne'

theorem first : clampedKnot 512 13 = 0 := by norm_num [clampedKnot]

theorem last {index : ℕ} (hi : 525 ≤ index) : clampedKnot 512 index = 1 := by
  have he : min 512 (index - 13) = 512 := by omega
  norm_num [clampedKnot, he, show (512 : ℝ) * Real.pi / 512 = Real.pi by ring]

theorem caps {index : ℕ} (hl : 14 ≤ index) (hr : index ≤ 524) :
    clampedKnot 512 14 / 2 < clampedKnot 512 index ∧
    clampedKnot 512 index < 1 - clampedKnot 512 14 / 2 := by
  have hp : 0 < clampedKnot 512 14 := first ▸ strict_step (left := 13) (right := 14) (by decide)
  have hs : clampedKnot 512 524 = 1 - clampedKnot 512 14 := by
    norm_num [clampedKnot, show (511 : ℝ) * Real.pi / 512 = Real.pi - Real.pi / 512 by ring,
      Real.cos_pi_sub]
    <;> ring
  constructor
  · linarith [monotone hl]
  · linarith [monotone hr]

end

end Cartan.ClampedKnotGeometry
