import Cartan.Spec.cartan_folded_rows_smooth_relative
import Cartan.Spec.cartan_folded_knot_grid
import Cartan.Spec.cartan_fitted_row_span_polynomials
import Cartan.Spec.cartan_fitted_row_knot_divisibility
import Cartan.Spec.cartan_polynomial_spans_truncated_powers
import Cartan.Spec.cartan_truncated_powers_smooth_collars

namespace Cartan.Glue

theorem cartan_folded_rows_smooth_relative :
    Cartan.Spec.cartan_folded_knot_grid →
    Cartan.Spec.cartan_fitted_row_span_polynomials →
    Cartan.Spec.cartan_fitted_row_knot_divisibility →
    Cartan.Spec.cartan_polynomial_spans_truncated_powers →
    Cartan.Spec.cartan_truncated_powers_smooth_collars →
    Cartan.Spec.cartan_folded_rows_smooth_relative := by
  intro gridFacts spanPolynomials knotDivisibility reconstruct smoothPowers
  intro data param tolerance positive
  rcases gridFacts with ⟨leftEnd, rightEnd, increasing, clearance⟩
  let grid : ℕ → ℝ := fun index => Cartan.clampedKnot 512 (13 + index)
  have clearanceShifted (index : Fin 511) :
      Cartan.clampedKnot 512 14 / 2 < grid (index.val + 1) ∧
        grid (index.val + 1) < 1 - Cartan.clampedKnot 512 14 / 2 := by
    simpa [grid, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using clearance index
  have eachRow (band : Fin 96) : ∃ smooth : ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ENat)) smooth ∧
      (∀ value ∈ Set.Icc 0 1,
        value ≤ Cartan.clampedKnot 512 14 / 2 ∨ 1 - Cartan.clampedKnot 512 14 / 2 ≤ value →
        smooth value = Cartan.Folded.fittedRows data param band value) ∧
      ∀ order : ℕ, order ≤ 6 → ∀ value ∈ Set.Ioo 0 1,
        |iteratedDeriv order smooth value -
          iteratedDeriv order (Cartan.Folded.fittedRows data param band) value| < tolerance := by
    obtain ⟨pieces, spans, endpoint⟩ := spanPolynomials increasing data param band
    have jumps (index : Fin 511) : ∃ coefficient : ℝ,
        pieces (index.val + 1) - pieces index.val =
          Polynomial.C coefficient * (Polynomial.X - Polynomial.C (grid (index.val + 1))) ^ 13 := by
      simpa [grid, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        knotDivisibility increasing data param band pieces spans index
    obtain ⟨coefficients, representation⟩ :=
      reconstruct 511 grid (Cartan.Folded.fittedRows data param band) pieces
        leftEnd rightEnd increasing spans endpoint jumps
    exact smoothPowers 511 (pieces 0) (fun index => grid (index.val + 1)) coefficients
      (Cartan.Folded.fittedRows data param band) (Cartan.clampedKnot 512 14 / 2) tolerance
      clearanceShifted representation positive
  refine ⟨fun band => Classical.choose (eachRow band), ?_, ?_⟩
  · intro band
    exact ⟨(Classical.choose_spec (eachRow band)).1, (Classical.choose_spec (eachRow band)).2.1⟩
  · intro band
    exact (Classical.choose_spec (eachRow band)).2.2

end Cartan.Glue
