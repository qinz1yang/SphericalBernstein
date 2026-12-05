import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- A locally Lipschitz lift of the gated height of a smooth embedded physical solution is smooth on the punctured matrix base, including the axial face and singular matrix orbits. -/
def folded_embedded_orbit_height_smooth : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → Cartan.FoldedDoubledRayAtlas.Coordinates ray → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ lift : Cartan.AngularCylinder.Point 5 → ℝ, Cartan.FoldedDoubledRayAtlas.HeightValues param height lift → LocallyLipschitzOn Cartan.FoldedDoubledRayAtlas.puncturedBase lift → ContDiffOn ℝ Cartan.Round.smoothOrder lift Cartan.FoldedDoubledRayAtlas.puncturedBase)

end Cartan.Spec
