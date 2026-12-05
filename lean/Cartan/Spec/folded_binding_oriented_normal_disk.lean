import Cartan.Defs
import Cartan.Lib.FoldedBindingDisk

namespace Cartan.Spec

/-- Given a disk representative of the base ray with equatorial jet, the second folded-frame samples admit a smooth matrix-disk representative at zero. It agrees with the samples on a uniform binding collar for every rotation and signed label, including both walls. -/
def folded_binding_oriented_normal_disk : Prop :=
  ∀ (base : Cartan.FoldedBase) (ray : Cartan.Vec 5 → Cartan.FoldedBindingDisk.Blocks), Cartan.FoldedBindingDisk.EquatorialJet ray → Cartan.FoldedBindingDisk.Agrees ray (Cartan.FoldedBindingDisk.sectionSample (fun beta label => (Cartan.foldedFrame Cartan.firstScale Cartan.secondScale base beta label).1)) → ∃ normal : Cartan.Vec 5 → Cartan.FoldedBindingDisk.Blocks, ContDiffAt ℝ Cartan.Round.smoothOrder normal 0 ∧ Cartan.FoldedBindingDisk.Agrees normal (Cartan.FoldedBindingDisk.sectionSample (fun beta label => (Cartan.foldedFrame Cartan.firstScale Cartan.secondScale base beta label).2))

end Cartan.Spec
