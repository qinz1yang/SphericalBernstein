import Cartan.Defs
import Cartan.Lib.PhysicalOrderedChordSupport

namespace Cartan.Spec

/-- Assemble the four alternatives in baseChord to prove support for every pair whose anchor has nonnegative ordered label. -/
def cartan_physical_ordered_positive_anchor_support : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter), (dim = 4 ∨ dim = 6) → Cartan.baseBounds dim center → Cartan.baseChord dim center → Cartan.PhysicalOrderedChordSupport.ShortChordSupport dim center → Cartan.PhysicalOrderedChordSupport.PositiveAnchorSupport center

end Cartan.Spec
