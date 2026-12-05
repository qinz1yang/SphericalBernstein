import Cartan.Defs
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- At a zero source matrix the exact fitted binding collar gives a smooth lift with injective differential in the axial-sphere and matrix-disk coordinates. -/
def folded_lift_binding_differential : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → ∀ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift (Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows)) lift → ∀ point, Cartan.FoldedOrbitLift.matrixPart point = 0 → ContMDiffAt (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) Cartan.Round.smoothOrder lift point ∧ Function.Injective (mfderiv (modelWithCornersSelf ℝ (Cartan.Vec (dim + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 5))) lift point)

end Cartan.Spec
