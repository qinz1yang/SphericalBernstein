import Cartan.Spec.folded_binding_first_span_row_factors
import Cartan.Lib.ClampedKnotGeometry

namespace Cartan.Proof

open Polynomial

private abbrev firstHalfSpan := Set.Icc (0 : ℝ) (clampedKnot 512 14 / 2)

private theorem below_first_knot {value : ℝ} (mem : value ∈ firstHalfSpan) :
    value < clampedKnot 512 14 :=
  mem.2.trans_lt (ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)).1

private theorem below_one_on_span {value : ℝ} (mem : value ∈ firstHalfSpan) : value < 1 := calc
  value < clampedKnot 512 14 := below_first_knot mem
  _ ≤ clampedKnot 512 525 := ClampedKnotGeometry.monotone (by decide : 14 ≤ 525)
  _ = 1 := ClampedKnotGeometry.last (by decide)

private theorem initial_knot_zero {index : ℕ} (early : index ≤ 13) :
    clampedKnot 512 index = 0 := by
  simp [clampedKnot, Nat.sub_eq_zero_of_le early]

private theorem piece_after_first (degree index : ℕ) (late : 14 ≤ index)
    {value : ℝ} (mem : value ∈ firstHalfSpan) : splinePiece 512 degree index value = 0 := by
  induction degree generalizing index with
  | zero =>
    have before := (below_first_knot mem).trans_le (ClampedKnotGeometry.monotone late)
    simp [splinePiece, before.not_ge]
  | succ degree recur =>
    rw [splinePiece, recur index late, recur (index + 1) (by omega)]
    simp

private theorem first_piece_factor (degree index power : ℕ) (bound : power ≤ index + degree - 13) :
    ∃ poly : Polynomial ℝ, ∀ value ∈ firstHalfSpan,
      splinePiece 512 degree index value = value ^ power * poly.eval value := by
  induction degree generalizing index power with
  | zero =>
    rcases lt_trichotomy index 13 with early | same | late
    · refine ⟨0, fun value mem => ?_⟩
      have upper := initial_knot_zero (index := index + 1) (by omega)
      simp [splinePiece, upper, not_lt.mpr mem.1]
    · subst index
      have power_zero : power = 0 := by omega
      subst power
      refine ⟨1, fun value mem => ?_⟩
      rw [splinePiece, ClampedKnotGeometry.first, if_pos ⟨mem.1, below_first_knot mem⟩]
      simp
    · exact ⟨0, fun value mem => by simp [piece_after_first 0 index late mem]⟩
  | succ degree recur =>
    by_cases early : index ≤ 13
    · obtain ⟨right, right_eval⟩ := recur (index + 1) power (by omega)
      have left_factor : ∃ left : Polynomial ℝ, ∀ value ∈ firstHalfSpan,
          value * splinePiece 512 degree index value = value ^ power * left.eval value := by
        cases power with
        | zero =>
          obtain ⟨poly, poly_eval⟩ := recur index 0 (Nat.zero_le _)
          exact ⟨X * poly, fun value mem => by simp [poly_eval value mem]⟩
        | succ power =>
          obtain ⟨poly, poly_eval⟩ := recur index power (by omega)
          refine ⟨poly, fun value mem => ?_⟩
          rw [poly_eval value mem, pow_succ]
          ring
      obtain ⟨left, left_eval⟩ := left_factor
      refine ⟨C (clampedKnot 512 (index + degree + 1))⁻¹ * left +
        (C (clampedKnot 512 (index + degree + 2)) - X) *
          C (clampedKnot 512 (index + degree + 2) - clampedKnot 512 (index + 1))⁻¹ * right,
        fun value mem => ?_⟩
      simp only [splinePiece, initial_knot_zero early, sub_zero, div_eq_mul_inv, right_eval value mem,
        eval_add, eval_mul, eval_sub, eval_C, eval_X]
      linear_combination (clampedKnot 512 (index + degree + 1))⁻¹ * left_eval value mem
    · exact ⟨0, fun value mem => by simp [piece_after_first (degree + 1) index (by omega) mem]⟩

theorem folded_binding_first_span_row_factors : Cartan.Spec.folded_binding_first_span_row_factors := by
  classical
  intro data param rows caps
  have factors (index : Fin 525) := first_piece_factor 13 index.val index.val (by omega)
  choose factor factor_eval using factors
  let term (band : Fin 96) (index : Fin 525) : Polynomial ℝ :=
    if 3 * band.val ≤ index.val ∧ index.val < 14 then
      X ^ (index.val - 3 * band.val) * factor index * C (fitControl data.profile band index param).re
    else 0
  refine ⟨fun band => ∑ index, term band index, fun band value mem => ?_⟩
  rw [(caps band).2 value ⟨mem.1, (below_one_on_span mem).le⟩ (Or.inl mem.2),
    Folded.fittedRows, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [basisSpline, if_neg (below_one_on_span mem).ne]
  by_cases active : 3 * band.val ≤ index.val ∧ index.val < 14
  · have combine : 3 * band.val + (index.val - 3 * band.val) = index.val := by omega
    simp only [factor_eval index value mem, term, if_pos active, eval_mul, eval_C, eval_X_pow,
      ← mul_assoc, ← pow_add, combine]
  · rw [show term band index = 0 by simp [term, active], eval_zero, mul_zero]
    by_cases late : 14 ≤ index.val
    · rw [piece_after_first 13 index.val late mem, zero_mul]
    · have forced : index.val < min (3 * band.val) 14 := by omega
      simp [fitControl, forced]

end Cartan.Proof
