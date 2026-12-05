import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- On the punctured open collar, the regular-radius physical sample orbits are exactly the pairs read at matrix keys, for each unit axial direction. -/
def binding_polar_punctured_sample_orbits : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows), let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (height : Cartan.Field ℝ) (width : ℝ), 0 < width → width < 1 → ∀ (projection : Cartan.Vec 5 → Cartan.Vec 5) (vertical : Cartan.Vec 5 → ℝ), Cartan.BindingPolarChamber.ReadsMeridian width (Cartan.BindingPolarChamber.meridian param sectionMap height) projection vertical → Cartan.BindingPolarChamber.OrbitOn (Cartan.FoldedEndpointOrbitClosure.samples dim (Cartan.Folded.physicalAngularGraph param sectionMap height)) (Set.Ioo 0 (width ^ 2)) width projection vertical

end Cartan.Spec
