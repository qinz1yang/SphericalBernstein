import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- The sampled image is preserved by rotations, axial orthogonal transformations and reflection. Its ray-positive unit normal transforms ordinarily under the first two actions and with a minus sign under reflection. -/
def cartan_fitted_graph_normal_character : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (graph : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k) (ray : Cartan.Sphere (k + 4) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 graph normal → Cartan.PhysicalTubeTransfer.Samples (Cartan.physicalPoint center) (fun foot => (graph foot).val) → Cartan.PhysicalTubeTransfer.Samples (Cartan.PhysicalGraphRaySamples.sectionRay center) ray → Set.range graph = Cartan.PhysicalSignedTube.surface k center → (∀ foot, 0 < inner ℝ (normal (graph foot).val) (ray foot)) → Cartan.invariant (Cartan.PhysicalSignedTube.surface k center) ∧ Cartan.sigma '' Cartan.PhysicalSignedTube.surface k center = Cartan.PhysicalSignedTube.surface k center ∧ (∀ rotation orthogonal point, point ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center) → normal (Cartan.act rotation orthogonal point) = Cartan.act rotation orthogonal (normal point)) ∧ (∀ point ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), normal (Cartan.reflection k point) = -Cartan.reflection k (normal point))

end Cartan.Spec
