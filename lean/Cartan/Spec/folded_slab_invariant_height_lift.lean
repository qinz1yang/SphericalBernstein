import Cartan.Defs
import Cartan.Lib.FoldedSlabRayCoordinates

namespace Cartan.Spec

/-- In a given smooth ray chart the height of a closed-gate physical solution lifts to a smooth function of log radius and nonzero matrix. On every rotated unit source direction it equals the given closed-label height. -/
def folded_slab_invariant_height_lift : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedSlabRayCoordinates.Chart param sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∃ field : Cartan.FoldedSlabRayCoordinates.Base → ℝ, Cartan.FoldedSlabRayCoordinates.HeightLift height field)

end Cartan.Spec
