import Cartan.Defs
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- On the nonzero-matrix locus the buffered slice gives full differential rank, including the splitting directions at a double eigenvalue and the collapsed axial block. -/
def folded_lift_buffered_angular_rank : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift (Cartan.Folded.dilatedSection param sectionMap) lift → ∀ point, Cartan.FoldedOrbitLift.matrixPart point ≠ 0 → ContMDiffAt (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) Cartan.Round.smoothOrder lift point → Function.Injective (mfderiv (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) lift point)

end Cartan.Spec
