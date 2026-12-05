import Cartan.Defs
import Cartan.Lib.FoldedOrbitChordTransfer

namespace Cartan.Spec

/-- At every point of the closed signed parameter rectangle, the sampled base has its three matrix eigenvalues in the physical chamber order and its axial coefficient is nonnegative. -/
def physical_base_section_order : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), Cartan.baseBounds k center → ∀ site ∈ Cartan.PhysicalChamberOrbitChords.box, let point := (Cartan.physicalFrame center site.1 site.2).1; Cartan.FoldedOrbitChordTransfer.Sorted point ∧ 0 ≤ point 2

end Cartan.Spec
