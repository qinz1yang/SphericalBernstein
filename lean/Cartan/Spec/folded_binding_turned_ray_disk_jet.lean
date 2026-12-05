import Cartan.Defs
import Cartan.Lib.FoldedBindingDisk

namespace Cartan.Spec

/-- The turned unit base ray has a smooth matrix-disk formula through zero. Its value is the unit axial point and its differential inserts the matrix increment unchanged. -/
def folded_binding_turned_ray_disk_jet : Prop :=
  ∀ base : Cartan.FoldedBase, ∃ ray : Cartan.Vec 5 → Cartan.FoldedBindingDisk.Blocks, Cartan.FoldedBindingDisk.EquatorialJet ray ∧ Cartan.FoldedBindingDisk.Agrees ray (Cartan.FoldedBindingDisk.sectionSample (fun beta label => (Cartan.foldedFrame Cartan.firstScale Cartan.secondScale base beta label).1))

end Cartan.Spec
