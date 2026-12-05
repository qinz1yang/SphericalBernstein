import Cartan.Defs

namespace Cartan.Spec

/-- A polynomial plus a finite combination of positive-part powers has a globally smooth approximation with exact values on the closed collars and uniform errors below tolerance through derivative order six. -/
def cartan_truncated_powers_smooth_collars : Prop :=
  ∀ (last : ℕ) (base : Polynomial ℝ) (centers coefficients : Fin last → ℝ) (row : ℝ → ℝ) (collar tolerance : ℝ), (∀ index, collar < centers index ∧ centers index < 1 - collar) → Set.EqOn row (fun value => base.eval value + Finset.univ.sum (fun index : Fin last => coefficients index * (max (value - centers index) 0) ^ 13)) (Set.Icc 0 1) → 0 < tolerance → ∃ smooth : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ENat)) smooth ∧ (∀ value ∈ Set.Icc 0 1, value ≤ collar ∨ 1 - collar ≤ value → smooth value = row value) ∧ ∀ order : ℕ, order ≤ 6 → ∀ value ∈ Set.Ioo 0 1, |iteratedDeriv order smooth value - iteratedDeriv order row value| < tolerance

end Cartan.Spec
