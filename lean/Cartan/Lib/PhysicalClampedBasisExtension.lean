import Cartan.Lib.ClampedSplineInteriorJets
import Cartan.Lib.SplineKnotContribution

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.PhysicalClampedBasisExtension

open SplineKnotContribution

private def phase (spans index : ℕ) : ℝ := (min spans (index - 13) : ℕ) * Real.pi / spans

private theorem phase_mem {spans : ℕ} (positive : 0 < spans) (index : ℕ) :
    phase spans index ∈ Icc 0 Real.pi := by
  have hp : (0 : ℝ) < spans := by exact_mod_cast positive
  have bound : ((min spans (index - 13) : ℕ) : ℝ) ≤ spans := by exact_mod_cast min_le_left _ _
  exact ⟨by unfold phase; positivity, (div_le_iff₀ hp).mpr (by nlinarith [Real.pi_pos])⟩

private theorem knot_mono {spans : ℕ} (positive : 0 < spans) : Monotone (clampedKnot spans) := by
  intro first second bound
  have ordered : phase spans first ≤ phase spans second := by unfold phase; gcongr
  have cosine := Real.strictAntiOn_cos.antitoneOn (phase_mem positive first) (phase_mem positive second) ordered
  change (1 - Real.cos (phase spans first)) / 2 ≤ (1 - Real.cos (phase spans second)) / 2
  linarith

private theorem knot_last {spans index : ℕ} (positive : 0 < spans) (large : spans + 13 ≤ index) :
    clampedKnot spans index = 1 := by
  have hp : (spans : ℝ) ≠ 0 := by positivity
  rw [clampedKnot, min_eq_left (by omega)]
  simp [mul_div_cancel_left₀, hp]

theorem first_positive {spans : ℕ} (positive : 0 < spans) : 0 < clampedKnot spans 14 := by
  have phasePos : 0 < phase spans 14 := by
    simp only [phase, show (14 : ℕ) - 13 = 1 by decide, min_eq_right (show 1 ≤ spans by omega), Nat.cast_one, one_mul]
    positivity
  have cosine := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (phase_mem positive 14) phasePos
  rw [Real.cos_zero] at cosine
  change 0 < (1 - Real.cos (phase spans 14)) / 2
  linarith

private theorem last_lt_one {spans : ℕ} (positive : 0 < spans) : clampedKnot spans (spans + 12) < 1 := by
  have hp : (0 : ℝ) < spans := by exact_mod_cast positive
  have bound : min spans (spans + 12 - 13) < spans := by omega
  have phaseLt : phase spans (spans + 12) < Real.pi := by
    apply (div_lt_iff₀ hp).mpr
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast bound) Real.pi_pos
  have cosine := Real.strictAntiOn_cos (phase_mem positive _) (right_mem_Icc.mpr Real.pi_pos.le) phaseLt
  rw [Real.cos_pi] at cosine
  change (1 - Real.cos (phase spans (spans + 12))) / 2 < 1
  linarith

private theorem on_span {spans cell : ℕ} (positive : 0 < spans) {arg : ℝ}
    (left : clampedKnot spans cell ≤ arg) (right : arg < clampedKnot spans (cell+1)) (degree index : ℕ) :
    splinePiece spans degree index arg = branch (clampedKnot spans) cell degree index arg := by
  induction degree generalizing index with
  | zero =>
    have eqn : clampedKnot spans index ≤ arg ∧ arg < clampedKnot spans (index+1) ↔ index = cell := by
      constructor
      · rintro ⟨lo, hi⟩
        rcases lt_trichotomy index cell with before | same | after
        · exact False.elim (hi.not_ge ((knot_mono positive before).trans left))
        · exact same
        · exact False.elim (right.not_ge ((knot_mono positive after).trans lo))
      · rintro rfl
        exact ⟨left, right⟩
    simp only [splinePiece, eqn, branch]
  | succ degree ih => simp only [splinePiece, branch, ih]

private theorem branch_at_one {spans : ℕ} (positive : 0 < spans) (degree index : ℕ) :
    branch (clampedKnot spans) (spans+12) degree index 1 = (if index = spans+12 then 1 else 0) := by
  induction degree generalizing index with
  | zero => rfl
  | succ degree ih =>
    rw [branch, ih, ih]
    by_cases same : index = spans + 12
    · subst index
      simp [knot_last positive (show spans + 13 ≤ spans + 12 + degree + 1 by omega),
        sub_ne_zero.mpr (last_lt_one positive).ne']
    · by_cases next : index+1 = spans+12
      · simp [same, next, knot_last positive (show spans+13 ≤ index+degree+2 by omega)]
      · simp only [ite_eq_right same, ite_eq_right next, mul_zero, add_zero]

def extend {spans : ℕ} (index : Fin (spans + 13)) (arg : ℝ) : ℝ :=
  if arg < 0 then branch (clampedKnot spans) 13 13 index.val arg
  else if 1 < arg then branch (clampedKnot spans) (spans+12) 13 index.val arg else basisSpline index arg

theorem extend_eq {spans : ℕ} (index : Fin (spans+13)) {arg : ℝ} (inside : arg ∈ Icc 0 1) :
    extend index arg = basisSpline index arg := by simp [extend, inside.1.not_gt, inside.2.not_gt]

theorem extend_smooth {spans : ℕ} (positive : 0 < spans) (index : Fin (spans+13)) : ContDiff ℝ 12 (extend index) := by
  rw [contDiff_iff_contDiffAt]
  intro site
  by_cases left : site ≤ 0
  · apply ((branch_smooth (clampedKnot spans) 13 13 index.val).of_le (by norm_num : (12 : ℕ∞ω) ≤ ∞)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (left.trans_lt (first_positive positive)), gt_mem_nhds (left.trans_lt zero_lt_one)] with arg first below
    by_cases outside : arg < 0
    · simp [extend, outside]
    · rw [extend_eq index ⟨le_of_not_gt outside, below.le⟩, basisSpline, ite_eq_right below.ne]
      apply on_span positive _ first
      simpa [clampedKnot] using le_of_not_gt outside
  · by_cases right : 1 ≤ site
    · apply ((branch_smooth (clampedKnot spans) (spans+12) 13 index.val).of_le (by norm_num : (12 : ℕ∞ω) ≤ ∞)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ((last_lt_one positive).trans_le right), lt_mem_nhds (zero_lt_one.trans_le right)] with arg last above
      rcases lt_trichotomy arg 1 with below | rfl | outside
      · rw [extend_eq index ⟨above.le, below.le⟩, basisSpline, ite_eq_right below.ne]
        apply on_span positive last.le
        rwa [knot_last positive (by omega)]
      · rw [extend_eq index ⟨zero_le_one, le_rfl⟩, basisSpline, ite_eq_left rfl, branch_at_one positive]
      · simp [extend, above.not_gt, outside]
    · have inside : site ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge left, lt_of_not_ge right⟩
      apply (ClampedSplineInteriorJets.basisSpline_contDiffAt positive index inside).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds inside] with arg member using extend_eq index ⟨member.1.le, member.2.le⟩

end Cartan.PhysicalClampedBasisExtension
