import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayCone

namespace Cartan.Spec

/-- Any ambient field that is smooth at the unit ray points and reads their amplitudes has projected angular gradient of norm one there. This includes the two focal walls at each signed time. -/
def folded_doubled_amplitude_gradient : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayCone.SquareSamples param sectionMap ray → ∀ field : Cartan.AngularCylinder.Point 6 → ℝ, Cartan.FoldedDoubledRayCone.OnUnitRays ray (fun point amplitude => ContDiffAt ℝ Cartan.Round.smoothOrder field point ∧ field point = amplitude) → Cartan.FoldedDoubledRayCone.OnUnitRays ray (fun point _ => ‖(Cartan.AngularCylinder.grad field point).2‖ = 1)

end Cartan.Spec
