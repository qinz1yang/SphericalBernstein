import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- For any smooth signed binding field and any positive cutoff scale, splice the field with the physical trace divided by the angular parallel volume ratio. On a neighborhood of each tested tube point its density error equals the localized binding error. -/
def cartan_folded_angular_force_splice : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := 3 / ((dim : ℝ) - 1); Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ scale : ℝ, 0 < scale → ∀ core : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim core → ∃ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force ∧ Cartan.FoldedCenterPreparation.EqualTubeGerms (Cartan.Folded.volumeError param sectionMap force) (Cartan.FoldedCenterPreparation.bindingError param scale sectionMap core)

end Cartan.Spec
