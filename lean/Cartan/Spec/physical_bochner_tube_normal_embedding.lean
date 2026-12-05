import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- Recover a center parametrization with the supplied field perpendicular to its tangent space. Keep the image and closed slab data of the parametrization. -/
def physical_bochner_tube_normal_embedding : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∃ base : Cartan.PhysicalTubeTransfer.Parametrization k, Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 base normal ∧ Set.range base = Cartan.PhysicalSignedTube.surface k center ∧ Set.InjOn (Cartan.PhysicalSignedTube.rayMap base normal) (Cartan.PhysicalTubeTransfer.slab k) ∧ Cartan.PhysicalTubeTransfer.FullRank base normal

end Cartan.Spec
