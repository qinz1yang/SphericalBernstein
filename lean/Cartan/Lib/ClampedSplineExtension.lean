import Cartan.Lib.ClampedKnotGeometry
import Cartan.Lib.SplineKnotContribution

namespace Cartan.ClampedSplineExtension

open Set ClampedKnotGeometry SplineKnotContribution

noncomputable section

private abbrev knots := clampedKnot 512

def selected : ℕ → ℝ → ℕ
  | 0, _ => 13
  | count + 1, x => if knots (count + 14) ≤ x then count + 14 else selected count x

theorem selected_tail (count : ℕ) {x : ℝ} (hx : knots (count + 13) ≤ x) :
    selected count x = count + 13 := by
  cases count with
  | zero => rfl
  | succ count => exact ite_eq_left hx

private theorem selected_mem (count : ℕ) {x : ℝ} (hl : 0 ≤ x) (hr : x < knots (count + 14)) :
    knots (selected count x) ≤ x ∧ x < knots (selected count x + 1) := by
  induction count with
  | zero => exact ⟨ClampedKnotGeometry.first.le.trans hl, hr⟩
  | succ count ih =>
    by_cases h : knots (count + 14) ≤ x
    · rw [selected, ite_eq_left h]
      exact ⟨h, hr⟩
    · rw [selected, ite_eq_right h]
      exact ih (lt_of_not_ge h)

theorem piece_on_cell {x : ℝ} {cell : ℕ} (hl : knots cell ≤ x) (hr : x < knots (cell + 1))
    (degree index : ℕ) : splinePiece 512 degree index x = branch knots cell degree index x := by
  induction degree generalizing index with
  | zero =>
    have he : knots index ≤ x ∧ x < knots (index + 1) ↔ index = cell := by
      constructor
      · rintro ⟨ha, hb⟩
        rcases lt_trichotomy index cell with h | h | h
        · exact False.elim (hb.not_ge ((ClampedKnotGeometry.monotone h).trans hl))
        · exact h
        · exact False.elim (hr.not_ge ((ClampedKnotGeometry.monotone h).trans ha))
      · rintro rfl
        exact ⟨hl, hr⟩
    change (if knots index ≤ x ∧ x < knots (index + 1) then _ else _) = _
    simp only [he, branch]
  | succ degree ih => simp only [splinePiece, branch, ih, knots]

def extension (count degree index : ℕ) (x : ℝ) : ℝ :=
  branch knots (selected count x) degree index x

theorem branch_last (degree index : ℕ) : branch knots 524 degree index 1 =
    (if index = 524 then 1 else 0) := by
  have he : knots 524 ≠ 1 := by
    have hn := simple (knot := 524) (by decide) (by decide) 525 (by decide)
    simpa [last (index := 525) (by decide)] using hn.symm
  induction degree generalizing index with
  | zero => rfl
  | succ degree ih =>
    rw [branch, ih index, ih (index + 1)]
    by_cases h : index = 524
    · subst index
      simp [knots, last (index := 524 + degree + 1) (by omega), sub_ne_zero.mpr he.symm]
    · by_cases hnext : index + 1 = 524
      · have hn : knots (index + degree + 2) = 1 := last (by omega)
        simp [h, hnext, hn]
      · simp [h, hnext]

theorem extension_eq (index : Fin 525) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extension 511 13 index.val x = basisSpline (spans := 512) index x := by
  by_cases he : x = 1
  · subst x
    have h := selected_tail 511 (x := 1) (ClampedKnotGeometry.monotone (show 524 ≤ 525 by decide) |>.trans
      (last (index := 525) (by decide)).le)
    rw [extension, h, branch_last, basisSpline, ite_eq_left rfl]
  · have hr : x < knots (511 + 14) := by rw [show knots (511 + 14) = 1 from last (by decide)]; exact lt_of_le_of_ne hx.2 he
    have hm := selected_mem 511 hx.1 hr
    rw [basisSpline, ite_eq_right he]
    exact (piece_on_cell hm.1 hm.2 _ _).symm

end

end Cartan.ClampedSplineExtension
