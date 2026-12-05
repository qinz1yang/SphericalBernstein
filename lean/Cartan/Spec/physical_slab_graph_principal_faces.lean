import Cartan.Defs
import Cartan.Lib.PhysicalGraphChamberProfile

namespace Cartan.Spec

/-- The rotated and reflected orbits of the open positive graph meridian are dense in the full signed graph. The omitted faces have zero normalized graph area. -/
def physical_slab_graph_principal_faces : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ base ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), |height base| < 1 / 1024) → let graph := Cartan.PhysicalChordGauge.graphSet k center normal height; let principal := Cartan.PhysicalGraphChamberProfile.principalSet k (Cartan.PhysicalDistanceHomotopy.displacedSection k center height); closure principal = graph ∧ (Cartan.PhysicalChordGauge.areaMeasure (Cartan.PhysicalChordGauge.halfDim k) graph) (graph ∩ principalᶜ) = 0

end Cartan.Spec
