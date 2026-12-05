import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- The full graph has twice the Hausdorff mass of its restriction to the positive base samples. Reflection exchanges the two open halves and the omitted graph strata have zero mass. -/
def physical_short_graph_reflection_doubling : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → Cartan.area (Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height) = 2 * Cartan.area (Cartan.Round.graph (Cartan.FoldedEndpointOrbits.positiveSamples k (Cartan.physicalPoint center)) normal height)

end Cartan.Spec
