import Cartan.Defs

namespace Cartan.Spec

/-- For every positive number of spans, each degree-thirteen clamped basis function is twice continuously differentiable on the open unit interval, including at every simple interior knot. -/
def cartan_clamped_basis_interior_c2 : Prop :=
  ∀ (spans : ℕ), 0 < spans → ∀ index : Fin (spans + 13), ContDiffOn ℝ 2 (Cartan.basisSpline (spans := spans) index) (Set.Ioo (0 : ℝ) 1)

end Cartan.Spec
