import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- Lemma 20 produces a smooth embedded minimal sphere that is a signed normal graph of height strictly less than 1/320000 over the specified finite-regularity center. The graph equality, height and mean-curvature conclusion refer to one endpoint. -/
def cartan_physical_distance_minimal_graph : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.PhysicalChamberForms.UpperCounts k center → Cartan.PhysicalChamberForms.LowerCounts k center → ∃ (height : Cartan.Vec (k + 6) → ℝ) (endpoint : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5)), Cartan.PhysicalSignedTube.ShortSignedHeight k center height ∧ Cartan.Round.Embedding (dim := k + 4) endpoint ∧ Set.range endpoint = Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height ∧ Cartan.Round.Minimal (k + 4) (Cartan.Round.inSpace (Set.range endpoint))

end Cartan.Spec
