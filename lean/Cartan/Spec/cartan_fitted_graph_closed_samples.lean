import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- The graph and its base-ray field realize the two closed chamber samples. The range of the graph is exactly the prescribed orbit surface. -/
def cartan_fitted_graph_closed_samples : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k) (height : Cartan.Sphere (k + 4) → ℝ) (graph : Cartan.PhysicalTubeTransfer.Parametrization k), (k = 4 ∨ k = 6) → Cartan.PhysicalTubeTransfer.BaseFrame k center base baseNormal → Cartan.PhysicalGraphRaySamples.AngleSamples center height → (∀ foot, (graph foot).val = Cartan.Round.normalPoint (base foot).val (baseNormal (base foot).val) (height foot)) → Cartan.PhysicalTubeTransfer.Samples (Cartan.physicalPoint center) (fun foot => (graph foot).val) ∧ Cartan.PhysicalTubeTransfer.Samples (Cartan.PhysicalGraphRaySamples.sectionRay center) (Cartan.PhysicalGraphRaySamples.rayAlong base baseNormal height) ∧ Set.range graph = Cartan.PhysicalSignedTube.surface k center

end Cartan.Spec
