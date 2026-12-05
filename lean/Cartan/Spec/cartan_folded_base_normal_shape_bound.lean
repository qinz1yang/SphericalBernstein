import Cartan.Defs
import Cartan.Spec.cartan_folded_base_source_coverage

namespace Cartan.Spec

/-- The section and orbit curvature inequalities bound the differential of the sampled unit normal by 48 times the position differential across the source sphere. -/
def cartan_folded_base_normal_shape_bound : Prop :=
  Cartan.Spec.cartan_folded_base_source_coverage → ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∀ (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.NormalEmbedding ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base normal → Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).1) (fun foot => (base foot).val) → Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).2) (fun foot => normal (base foot).val) → Cartan.PhysicalTubeTransfer.ShapeBound base normal 48

end Cartan.Spec
