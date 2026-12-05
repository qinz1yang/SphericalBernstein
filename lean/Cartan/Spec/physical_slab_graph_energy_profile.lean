import Cartan.Defs
import Cartan.Lib.PhysicalGraphChamberProfile

namespace Cartan.Spec

/-- At every rotated or reflected principal sample, the geometric squared gauge equals the positive chamber's distanceSquare. Its derivative term uses the inverse Gram matrix of the displaced meridian. -/
def physical_slab_graph_energy_profile : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ base ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), |height base| < 1 / 1024) → Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) (Cartan.PhysicalChordGauge.graphSet k center normal height) → Cartan.PhysicalGraphChamberProfile.HasProfile k (Cartan.PhysicalDistanceHomotopy.displacedSection k center height) (Cartan.PhysicalChordGauge.energy k center normal height) (Cartan.PhysicalDistanceHomotopy.distanceSquare k center height)

end Cartan.Spec
