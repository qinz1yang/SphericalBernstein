import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- Suppose a smooth normally framed embedding of the standard (k+4)-sphere has base curvature bounded in magnitude by 48 and smooth base normal coordinates for |s| < arctan(1/49). For a C4 embedded graph on the same source with C3 unit normal, height of magnitude at most 17/1000 and normal pairing with the base ray at least 3/4, injectivity of the full ray differential throughout |t| ≤ 1/1024 implies injectivity of the ray map on the entire closed slab. -/
def round_transverse_small_graph_tube_injective : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.NormalEmbedding (⊤ : ENat) (⊤ : ENat) base baseNormal → Cartan.PhysicalTubeTransfer.ShapeBound base baseNormal 48 → Cartan.Round.TubeCoordinates (Set.range base) baseNormal (Real.arctan (1 / 49)) → Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 parametrize normal → Cartan.PhysicalTubeTransfer.TransverseGraph base baseNormal parametrize normal → Cartan.PhysicalTubeTransfer.FullRank parametrize normal → Set.InjOn (Cartan.PhysicalSignedTube.rayMap parametrize normal) (Cartan.PhysicalTubeTransfer.slab k)

end Cartan.Spec
