import Cartan.Lib.ClampedSplineExtension
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set Polynomial

namespace Cartan.FoldedBindingFirstSpan

open Folded SplineKnotContribution

private abbrev knots := clampedKnot 512

private theorem zero_knot {index : ℕ} (small : index ≤ 13) : knots index = 0 := by
  simp [knots, clampedKnot, Nat.sub_eq_zero_of_le small]

private theorem past_branch {index : ℕ} (past : 13 < index) (degree : ℕ) (value : ℝ) :
    branch knots 13 degree index value = 0 := by
  induction degree generalizing index with
  | zero => simp [branch, past.ne']
  | succ degree ih => simp [branch, ih past, ih (index := index + 1) (by omega)]

private theorem branch_factor (degree index : ℕ) (order : ℕ) (bound : order + 13 ≤ index + degree) :
    ∃ factor : ℝ[X], ∀ value, branch knots 13 degree index value = value ^ order * factor.eval value := by
  by_cases past : 13 < index
  · exact ⟨0, fun value => by simp [past_branch past]⟩
  induction degree generalizing index order with
  | zero =>
    have eqIndex : index = 13 := by omega
    have eqOrder : order = 0 := by omega
    subst index order
    exact ⟨1, fun value => by simp [branch]⟩
  | succ degree ih =>
    have right : ∃ factor : ℝ[X], ∀ value, branch knots 13 degree (index + 1) value =
        value ^ order * factor.eval value := by
      by_cases high : 13 < index + 1
      · exact ⟨0, fun value => by simp [past_branch high]⟩
      · exact ih (index + 1) order (by omega) high
    obtain ⟨right, hr⟩ := right
    let upper := knots (index + degree + 2)
    let width := upper - knots (index + 1)
    have leftKnot := zero_knot (le_of_not_gt past)
    cases order with
    | zero =>
      by_cases supported : 13 ≤ index + degree
      · obtain ⟨left, hl⟩ := ih index 0 (by omega) past
        refine ⟨X * C (knots (index + degree + 1))⁻¹ * left + (C upper - X) * C width⁻¹ * right, ?_⟩
        intro value
        simp [branch, hl, hr, leftKnot, upper, width, div_eq_mul_inv]
        exact Or.inl (mul_comm ..)
      · have endZero := zero_knot (index := index + degree + 1) (by omega)
        refine ⟨(C upper - X) * C width⁻¹ * right, ?_⟩
        intro value
        simp [branch, leftKnot, endZero, hr, upper, width, div_eq_mul_inv]
    | succ order =>
      obtain ⟨left, hl⟩ := ih index order (by omega) past
      refine ⟨C (knots (index + degree + 1))⁻¹ * left + (C upper - X) * C width⁻¹ * right, ?_⟩
      intro value
      simp [branch, hl, hr, leftKnot, upper, width, div_eq_mul_inv, pow_succ] <;> ring

theorem collar_positive : 0 < knots 14 / 2 := by
  have := (ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)).1
  change knots 14 / 2 < knots 14 at this
  linarith

theorem fitted_factor (data : MovingData) (param : ℝ) (band : Fin 96) :
    ∃ factor : ℝ[X], ∀ value ∈ Icc 0 (clampedKnot 512 14 / 2),
      fittedRows data param band value = value ^ (3 * band.val) * factor.eval value := by
  classical
  have terms (index : Fin 525) : ∃ poly : ℝ[X], ∀ value ∈ Icc 0 (knots 14 / 2),
      basisSpline (spans := 512) index value * (fitControl data.profile band index param).re =
        value ^ (3 * band.val) * poly.eval value := by
    by_cases dropped : index.val < min (3 * band.val) 14
    · exact ⟨0, fun value _ => by simp [fitControl, dropped]⟩
    have basis_eq (value : ℝ) (inside : value ∈ Icc 0 (knots 14 / 2)) :
        basisSpline (spans := 512) index value = branch knots 13 13 index.val value := by
      have high : value < knots 14 := by linarith [inside.2, collar_positive]
      have one : knots 14 ≤ 1 := (ClampedKnotGeometry.monotone (show 14 ≤ 525 by decide)).trans_eq
        (ClampedKnotGeometry.last (by decide))
      rw [basisSpline, ite_eq_right (high.trans_le one).ne]
      exact ClampedSplineExtension.piece_on_cell (ClampedKnotGeometry.first.trans_le inside.1) high _ _
    by_cases past : 13 < index.val
    · exact ⟨0, fun value inside => by simp [basis_eq value inside, past_branch past]⟩
    obtain ⟨poly, hp⟩ := branch_factor 13 index.val (3 * band.val) (by omega)
    refine ⟨poly * C (fitControl data.profile band index param).re, ?_⟩
    intro value inside
    rw [basis_eq value inside, hp, eval_mul, eval_C, mul_assoc]
  choose pieces hp using terms
  refine ⟨∑ index, pieces index, ?_⟩
  intro value inside
  simp only [fittedRows, hp _ value inside, Polynomial.eval_finsetSum, Finset.mul_sum]

theorem capRows_factor {data : MovingData} {param : ℝ} {rows : BandRows}
    (cap : FoldedCenterPreparation.SmoothCapRows (fittedRows data param) rows) (band : Fin 96) :
    ∃ factor : ℝ[X], ∀ value ∈ Icc 0 (clampedKnot 512 14 / 2),
      rows band value = value ^ (3 * band.val) * factor.eval value := by
  obtain ⟨factor, agrees⟩ := fitted_factor data param band
  refine ⟨factor, fun value inside => ?_⟩
  have upper := (ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)).2
  rw [(cap band).2 value ⟨inside.1, by linarith [inside.2, collar_positive]⟩ (Or.inl inside.2)]
  exact agrees value inside

end Cartan.FoldedBindingFirstSpan
