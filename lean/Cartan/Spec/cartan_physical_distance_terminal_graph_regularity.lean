import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- A given time-one solution in the tube has a smooth minimal image. A smooth embedding of the standard sphere parametrizes exactly its graph for the supplied normal and height. -/
def cartan_physical_distance_terminal_graph_regularity : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.Solves k center 1 height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → ∃ endpoint : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5), Cartan.Round.Embedding (dim := k + 4) endpoint ∧ Set.range endpoint = Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height ∧ Cartan.Round.Minimal (k + 4) (Cartan.Round.inSpace (Set.range endpoint))

end Cartan.Spec
