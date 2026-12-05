import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- A closed-gate height has a locally Lipschitz lift in signed time and nonzero source matrix coordinates. It is even in time and reads the original height on every positive multiple of each regular-time source direction. -/
def folded_closed_gate_lipschitz_orbit_height : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∃ lift : Cartan.AngularCylinder.Point 5 → ℝ, Cartan.FoldedDoubledRayAtlas.HeightValues param height lift ∧ LocallyLipschitzOn Cartan.FoldedDoubledRayAtlas.puncturedBase lift)

end Cartan.Spec
