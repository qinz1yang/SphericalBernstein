import Cartan.Defs
import Cartan.Spec.cartan_folded_base_source_coverage

namespace Cartan.Spec

/-- An embedded folded base has a smooth unit spherical normal with the sign and values of the cofactor on every closed ordered sample. -/
def cartan_folded_base_sampled_unit_normal : Prop :=
  Cartan.Spec.cartan_folded_base_source_coverage → ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∀ base : Cartan.PhysicalTubeTransfer.Parametrization k, Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).1) (fun foot => (base foot).val) → Manifold.IsSmoothEmbedding (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (k + 5))) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base → ∃ normal : Cartan.PhysicalTubeTransfer.AmbientField k, Cartan.PhysicalTubeTransfer.NormalEmbedding ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base normal ∧ Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).2) (fun foot => normal (base foot).val)

end Cartan.Spec
