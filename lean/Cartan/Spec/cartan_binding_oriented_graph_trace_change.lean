import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- The frozen physical trace agrees in two local parametrizations of a Cartesian graph when the matrix coordinate change has positive determinant. -/
def cartan_binding_oriented_graph_trace_change : Prop :=
  ∀ (dim : ℕ) (physical : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Vec 2 → ℝ) (beta label : ℝ), Cartan.BindingDiagonalTrace.GraphSample physical height beta label → (Cartan.physicalGeometry dim physical beta label).trace = Cartan.BindingDiagonalTrace.graphTrace dim height (Cartan.BindingDiagonalTrace.planePart (physical beta label))

end Cartan.Spec
