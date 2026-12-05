import Cartan.Defs
import Cartan.Lib.QuarterFrozenTrace

namespace Cartan.Spec

/-- The three squared pointwise bounds at each of the 129 quarter nodes imply dyadic upper bounds for the compact trace, stripped trace and source gradient. -/
def cartan_quarter_trace_nodal_roots : Prop :=
  ∀ (moving : Cartan.MovingData), Cartan.quarterNodes moving → ∀ (index : Fin 129) (radial angularSq : ℝ), Cartan.unitSquare radial angularSq → let sample := Cartan.QuarterFrozenTrace.node index; |Real.sqrt (radial * angularSq) * Cartan.strippedTrace moving sample radial angularSq| ≤ 1 / 2 ^ 43 ∧ |Cartan.strippedTrace moving sample radial angularSq| ≤ 1 / 2 ^ 32 ∧ ‖Cartan.traceGrad (Cartan.strippedTrace moving sample) radial angularSq‖ ≤ 1 / 2 ^ 17

end Cartan.Spec
