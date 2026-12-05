import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- On the open positive chamber a smooth angular graph within the prepared slice tube is a unit regular meridian. Its two meridian velocities are independent, its axial radius is positive, and its three eigenvalue gaps are positive. -/
def folded_angular_principal_meridian : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 18) → Cartan.FoldedEndpointOrbits.RegularMeridian (Cartan.Folded.physicalAngularGraph param sectionMap height)

end Cartan.Spec
