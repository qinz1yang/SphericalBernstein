import Cartan.Defs
import Cartan.Lib.PhysicalOrderedChordSupport
import Cartan.Lib.FoldedLabelReflection

namespace Cartan.Spec

/-- Apply FoldedLabelReflection.frame_neg to both labels; its mirror preserves chord length and reverses the normal, preserving the absolute normal pairing. -/
def cartan_physical_ordered_signed_anchor_transfer : Prop :=
  ∀ (center : Cartan.PhysicalCenter), Cartan.PhysicalOrderedChordSupport.PositiveAnchorSupport center → Cartan.PhysicalTubeTransfer.OrderedSupport center

end Cartan.Spec
