import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- A globally twice continuously differentiable function agreeing on the center with a gated solution is a solution at the same time and obeys the same gate. -/
def physical_distance_gated_solution_trace_congruence : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), 0 < k → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (time radius : ℝ) (height representative : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center time height → Cartan.PhysicalDistanceHomotopy.Gate k center height radius → Set.EqOn representative height (Cartan.PhysicalDistanceSchauder.centerSet k center) → ContDiff ℝ 2 representative → Cartan.PhysicalDistanceHomotopy.Solves k center time representative ∧ Cartan.PhysicalDistanceHomotopy.Gate k center representative radius

end Cartan.Spec
