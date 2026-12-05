import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- On a graph with closed C² charts, a continuous height in the open slab gives a continuous squared gauge through the inverse foot and tangential projection. -/
def physical_slab_graph_energy_continuous : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalSignedTube.SignedTube k center normal → ContinuousOn height (Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center)) → (∀ base ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), |height base| < 1 / 1024) → Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) (Cartan.PhysicalChordGauge.graphSet k center normal height) → ContinuousOn (Cartan.PhysicalChordGauge.energy k center normal height) (Cartan.PhysicalChordGauge.graphSet k center normal height)

end Cartan.Spec
