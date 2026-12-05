import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- For an odd height, the coarse center derivative gate gives a positive normal pairing and intrinsic slope at most one quarter throughout the signed level graph. Every uniform height bound also bounds the signed distance on its carrier. -/
def folded_sharp_level_preliminary_angle : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ), (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ bound : ℝ, (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ bound) → ∀ point ∈ graph.carrier, graph.positivePairing point ∧ |graph.distance point| ≤ bound ∧ graph.slope point ≤ 1 / 4)

end Cartan.Spec
