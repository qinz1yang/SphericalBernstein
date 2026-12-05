import Cartan.Defs
import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.FoldedBindingBarrierComparison
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- The prescribed physical trace equation gives an exact formula for the absolute contact increment in terms of the angular volume error and the center density. Both traces use the same orientation along the height ray. -/
def folded_prescribed_contact_density_identity : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ logq label, label ∈ Set.Ioo 0 (Real.pi / 6) → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → |Cartan.FoldedBindingBarrierComparison.increment dim sectionMap height logq label| = |(1 - time) * Cartan.Folded.volumeError param sectionMap force axis ![logq, label, height logq label, 0, 0, 0] - time * Cartan.FoldedBindingSourceLoad.density dim sectionMap (Cartan.Folded.sectionBeta sectionMap logq label) label|

end Cartan.Spec
