import Cartan.Defs
import Cartan.Spec.cartan_folded_base_source_coverage

namespace Cartan.Spec

/-- The smooth sampled map has injective differential on every orbit stratum. Given injectivity, compactness makes it a smooth embedding. -/
def cartan_folded_base_position_embedding : Prop :=
  Cartan.Spec.cartan_folded_base_source_coverage → ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∀ base : Cartan.PhysicalTubeTransfer.Parametrization k, Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).1) (fun foot => (base foot).val) → ContMDiff (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (k + 5))) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base → Function.Injective base → Manifold.IsSmoothEmbedding (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (k + 5))) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base

end Cartan.Spec
