import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.FoldedEndpointOrbits

namespace Cartan.Spec

/-- For a continuous height on a signed tube, the height graph over the open positive base samples is a Borel subset of the sphere. -/
def physical_positive_graph_borel : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.Vec (k + 6) → ℝ, Continuous height → MeasurableSet (Cartan.Round.graph (Cartan.FoldedEndpointOrbits.positiveSamples k (Cartan.physicalPoint center)) normal height)

end Cartan.Spec
