import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.FoldedEndpointOrbits

namespace Cartan.Spec

/-- The graph over the positive base samples and its reflected image are disjoint for any height in the tube. Opposite source labels separate their feet, and injectivity on the slab separates the normal rays. -/
def physical_short_graph_opposite_halves_disjoint : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalSchauderVariation.inTube k center height → let half := Cartan.Round.graph (Cartan.FoldedEndpointOrbits.positiveSamples k (Cartan.physicalPoint center)) normal height; Disjoint half (Cartan.sigma '' half)

end Cartan.Spec
