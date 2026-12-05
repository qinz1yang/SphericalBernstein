import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.PhysicalHolderJetBounds

namespace Cartan.Spec

/-- The round normal graphs of ambient Hölder heights define a continuous compact-image map in the Vietoris topology, taking zero to the original surface. -/
def round_holder_graph_compact_image : Prop :=
  ∀ (dim : ℕ) (surface : Cartan.FoldedGateImages.Surface dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.Round.ClosedSurface (dim + 4) (surface : Set _) → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace (surface : Set _)) normal → ∀ order : ℕ, ∃ image : Cartan.PhysicalHolderJetBounds.Ambient dim order → Cartan.FoldedGateImages.Surface dim, image 0 = surface ∧ Continuous image ∧ ∀ height, (image height : Set _) = Cartan.Round.graph (surface : Set _) normal (Cartan.PhysicalHolderJetBounds.valueMap height)

end Cartan.Spec
