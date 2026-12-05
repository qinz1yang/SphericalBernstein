import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- The frozen Cartesian trace of a smooth signed height graph on regular diagonal matrices extends across all three eigenvalue walls and their intersection as a smooth, odd, permutation-invariant scalar. -/
def cartan_binding_weyl_graph_trace : Prop :=
  ∀ (dim : ℕ) (radius : ℝ), 0 < radius → ∀ height : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar radius height → ∃ width > (0 : ℝ), ∃ traceField : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar width traceField ∧ ∀ point : Cartan.Vec 2, ‖point‖ < width → Cartan.BindingDiagonalTrace.regularPair point → traceField point = Cartan.BindingDiagonalTrace.graphTrace dim height point

end Cartan.Spec
