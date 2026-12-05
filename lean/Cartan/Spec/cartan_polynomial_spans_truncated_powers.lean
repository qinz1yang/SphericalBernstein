import Cartan.Defs

namespace Cartan.Spec

/-- A row with polynomial span pieces and pure thirteenth-power jumps equals the first polynomial plus the corresponding sum of positive-part powers on the closed unit interval. -/
def cartan_polynomial_spans_truncated_powers : Prop :=
  ∀ (last : ℕ) (grid : ℕ → ℝ) (row : ℝ → ℝ) (pieces : ℕ → Polynomial ℝ), grid 0 = 0 → grid (last + 1) = 1 → StrictMonoOn grid (Set.Iic (last + 1)) → (∀ index < last + 1, ∀ value ∈ Set.Ico (grid index) (grid (index + 1)), (pieces index).eval value = row value) → (pieces last).eval 1 = row 1 → (∀ index : Fin last, ∃ coefficient : ℝ, pieces (index.val + 1) - pieces index.val = Polynomial.C coefficient * (Polynomial.X - Polynomial.C (grid (index.val + 1))) ^ 13) → ∃ coefficients : Fin last → ℝ, Set.EqOn row (fun value => (pieces 0).eval value + Finset.univ.sum (fun index : Fin last => coefficients index * (max (value - grid (index.val + 1)) 0) ^ 13)) (Set.Icc 0 1)

end Cartan.Spec
