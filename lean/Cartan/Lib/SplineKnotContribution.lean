import Mathlib

namespace Cartan.SplineKnotContribution

open scoped ContDiff

noncomputable section

def branch (knots : ℕ → ℝ) (cell : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, index, _ => if index = cell then 1 else 0
  | degree + 1, index, x =>
    (x - knots index) / (knots (index + degree + 1) - knots index) *
      branch knots cell degree index x +
    (knots (index + degree + 2) - x) / (knots (index + degree + 2) - knots (index + 1)) *
      branch knots cell degree (index + 1) x

theorem branch_smooth (knots : ℕ → ℝ) (cell degree index : ℕ) :
    ContDiff ℝ ∞ (branch knots cell degree index) := by
  induction degree generalizing index with
  | zero => exact contDiff_const
  | succ degree ih =>
    change ContDiff ℝ ∞ (fun x => _ * branch knots cell degree index x +
      _ * branch knots cell degree (index + 1) x)
    exact (((contDiff_id.sub contDiff_const).div_const _).mul (ih index)).add
      (((contDiff_const.sub contDiff_id).div_const _).mul (ih (index + 1)))

private def leftWeight (knots : ℕ → ℝ) (pivot index : ℕ) : ℝ :=
  if index ≤ pivot then ∏ k ∈ Finset.Ico index pivot, (knots k - knots pivot)⁻¹ else 0

private def rightWeight (knots : ℕ → ℝ) (pivot index : ℕ) : ℝ :=
  if pivot ≤ index then ∏ k ∈ Finset.Ico (pivot + 1) (index + 1), (knots k - knots pivot)⁻¹ else 0

def coefficient (knots : ℕ → ℝ) (pivot degree index : ℕ) : ℝ :=
  (knots (index + degree + 1) - knots index) * leftWeight knots pivot index *
    rightWeight knots pivot (index + degree + 1)

variable {knots : ℕ → ℝ} {pivot : ℕ}

private theorem left_shift (hs : ∀ k, k ≠ pivot → knots k ≠ knots pivot) (index : ℕ) :
    leftWeight knots pivot (index + 1) = (knots index - knots pivot) * leftWeight knots pivot index := by
  rcases lt_trichotomy index pivot with h | rfl | h
  · simp only [leftWeight, ite_eq_left h.le, ite_eq_left (show index + 1 ≤ pivot by omega)]
    rw [Finset.prod_eq_prod_Ico_succ_bot h]
    field_simp [sub_ne_zero.mpr (hs index h.ne)]
  · simp [leftWeight]
  · simp [leftWeight, h.not_ge, show ¬ index + 1 ≤ pivot by omega]

private theorem right_shift (hs : ∀ k, k ≠ pivot → knots k ≠ knots pivot) (index : ℕ) :
    rightWeight knots pivot index = (knots (index + 1) - knots pivot) *
      rightWeight knots pivot (index + 1) := by
  rcases lt_trichotomy (index + 1) pivot with h | h | h
  · simp [rightWeight, h.not_ge, show ¬ pivot ≤ index by omega]
  · subst pivot
    simp [rightWeight]
  · simp only [rightWeight, ite_eq_left h.le, ite_eq_left (show pivot ≤ index by omega)]
    rw [Finset.prod_Ico_succ_top (show pivot + 1 ≤ index + 1 by omega)]
    field_simp [sub_ne_zero.mpr (hs (index + 1) h.ne')]

private theorem cancel_width (hm : Monotone knots) (hs : ∀ k, k ≠ pivot → knots k ≠ knots pivot)
    {lo hi : ℕ} (hlt : lo < hi) (value : ℝ) :
    value / (knots hi - knots lo) * ((knots hi - knots lo) * leftWeight knots pivot lo *
      rightWeight knots pivot hi) = value * leftWeight knots pivot lo * rightWeight knots pivot hi := by
  by_cases he : knots hi = knots lo
  · by_cases hl : lo ≤ pivot
    · by_cases hr : pivot ≤ hi
      · have ha : knots lo = knots pivot := le_antisymm (hm hl) (he ▸ hm hr)
        have hb : knots hi = knots pivot := he.trans ha
        have hlo : lo = pivot := by by_contra hn; exact hs _ hn ha
        have hhi : hi = pivot := by by_contra hn; exact hs _ hn hb
        omega
      · simp [rightWeight, hr]
    · simp [leftWeight, hl]
  · field_simp [sub_ne_zero.mpr he]

private theorem coefficient_zero (hs : ∀ k, k ≠ pivot → knots k ≠ knots pivot) (hp : 0 < pivot)
    (index : ℕ) : (if index = pivot then (1 : ℝ) else 0) -
      (if index = pivot - 1 then 1 else 0) = coefficient knots pivot 0 index := by
  by_cases he : index = pivot
  · subst index
    have hn : knots (pivot + 1) - knots pivot ≠ 0 := sub_ne_zero.mpr (hs _ (by omega))
    simp [coefficient, leftWeight, rightWeight, hn, show pivot ≠ pivot - 1 by omega]
  · by_cases hl : index + 1 = pivot
    · subst pivot
      simp [coefficient, leftWeight, rightWeight]
      field_simp [sub_ne_zero.mpr (hs index (by omega))]
      <;> ring
    · rcases lt_or_gt_of_ne he with h | h
      · simp [coefficient, rightWeight, he, show index ≠ pivot - 1 by omega,
          show ¬ pivot ≤ index + 1 by omega]
      · simp [coefficient, leftWeight, he, show index ≠ pivot - 1 by omega, h.not_ge]

theorem branch_sub (hm : Monotone knots) (hp : 0 < pivot)
    (hs : ∀ k, k ≠ pivot → knots k ≠ knots pivot) (degree index : ℕ) (x : ℝ) :
    branch knots pivot degree index x - branch knots (pivot - 1) degree index x =
      coefficient knots pivot degree index * (x - knots pivot) ^ degree := by
  induction degree generalizing index with
  | zero => simpa [branch] using coefficient_zero hs hp index
  | succ degree ih =>
    simp only [branch]
    rw [show ∀ a b u v w z : ℝ, a*u + b*v - (a*w + b*z) = a*(u-w) + b*(v-z) by intros; ring,
      ih index, ih (index + 1), ← mul_assoc, ← mul_assoc, ← add_mul]
    have index_shift : index + 1 + degree + 1 = index + degree + 2 := by omega
    simp only [coefficient, index_shift]
    rw [cancel_width hm hs (by omega : index < index + degree + 1),
      cancel_width hm hs (by omega : index + 1 < index + degree + 2),
      right_shift hs (index + degree + 1), left_shift hs index, pow_succ]
    simp only [Nat.add_assoc]
    ring

end

end Cartan.SplineKnotContribution
