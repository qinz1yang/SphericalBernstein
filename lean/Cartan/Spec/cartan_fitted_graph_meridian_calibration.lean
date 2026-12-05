import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- On the regular positive meridian the ray-positive normal is the specified normalized cofactor. The certified pairing with the ray is at least 3/4 on the entire sphere, including singular samples. -/
def cartan_fitted_graph_meridian_calibration : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (graph : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k) (ray : Cartan.Sphere (k + 4) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.physicalBounds k center → Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 graph normal → Cartan.PhysicalTubeTransfer.Samples (Cartan.physicalPoint center) (fun foot => (graph foot).val) → Cartan.PhysicalTubeTransfer.Samples (Cartan.PhysicalGraphRaySamples.sectionRay center) ray → Set.range graph = Cartan.PhysicalSignedTube.surface k center → Continuous ray → (∀ foot, 0 < inner ℝ (normal (graph foot).val) (ray foot)) → (∀ rotation orthogonal point, point ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center) → normal (Cartan.act rotation orthogonal point) = Cartan.act rotation orthogonal (normal point)) → (∀ point ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface k center), normal (Cartan.reflection k point) = -Cartan.reflection k (normal point)) → (∀ beta label, Cartan.interior beta label → ∀ axis : Cartan.Vec k, ‖axis‖ = 1 → normal (Cartan.Folded.meridianPoint axis (Cartan.physicalPoint center beta label)) = Cartan.Folded.meridianPoint axis (Cartan.compactNormal (Cartan.physicalPoint center) beta label)) ∧ (∀ foot, 3 / 4 ≤ inner ℝ (normal (graph foot).val) (ray foot))

end Cartan.Spec
