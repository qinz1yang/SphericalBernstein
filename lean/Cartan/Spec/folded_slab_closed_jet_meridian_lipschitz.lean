import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- The closed jet gives a locally Lipschitz height in log radius and signed label on the slab, including the seam and both walls. -/
def folded_slab_closed_jet_meridian_lipschitz : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.univ ×ˢ Cartan.SharpContinuation.labels) → Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap height → LocallyLipschitzOn Cartan.FoldedSlabHeightIncidence.labelStrip (Function.uncurry height)

end Cartan.Spec
