import Cartan.Defs
import Cartan.Lib.FoldedBindingDisk

namespace Cartan.Spec

/-- A meridian section represented by an equatorial disk jet lifts through positive axial dilation to a smooth immersion at each binding point, in every source dimension. -/
def folded_binding_dilated_disk_immersion : Prop :=
  ∀ (dim : ℕ) (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (disk : Cartan.Vec 5 → Cartan.FoldedBindingDisk.Blocks), Cartan.FoldedBindingDisk.EquatorialJet disk → Cartan.FoldedBindingDisk.Agrees disk (Cartan.FoldedBindingDisk.sectionSample sectionMap) → ∀ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift (Cartan.Folded.dilatedSection param sectionMap) lift → ∀ point, Cartan.FoldedOrbitLift.matrixPart point = 0 → ContMDiffAt (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) Cartan.Round.smoothOrder lift point ∧ Function.Injective (mfderiv (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) lift point)

end Cartan.Spec
