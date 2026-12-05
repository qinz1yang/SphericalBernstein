import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- The range of a smooth embedding of a nonempty compact manifold into the round sphere has embedded Euclidean hypersurface patches, is compact and is nonempty. This includes dimension zero. -/
def round_compact_embedding_closed_range : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cartan.Round.Space n) M] [IsManifold (modelWithCornersSelf ℝ (Cartan.Round.Space n)) Cartan.Round.smoothOrder M] [T2Space M] [CompactSpace M] [Nonempty M] (embedding : M → Cartan.Sphere (n + 1)), Cartan.Round.Embedding embedding → Cartan.Round.ClosedSurface n (Set.range embedding)

end Cartan.Spec
