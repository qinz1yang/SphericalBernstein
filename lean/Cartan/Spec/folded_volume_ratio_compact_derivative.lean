import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- On each compact interval of log radii, six-jet control of the rows gives a common bound for the differential of the parallel Jacobian in the prepared inverse metric, uniformly up to the angular walls. -/
def folded_volume_ratio_compact_derivative : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ left right : ℝ, ∃ bound : ℝ, 0 ≤ bound ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.FoldedTubeVolumeJets.RatioSlopeOn param (Cartan.Folded.roundSection moving rows) (Set.Icc left right) bound)

end Cartan.Spec
