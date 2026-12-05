import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- On an axial end common to sufficiently fine centers, the differential of the parallel Jacobian has uniformly bounded length in the prepared inverse tube metric. -/
def folded_volume_ratio_axial_derivative : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∃ left bound : ℝ, 0 ≤ bound ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.FoldedTubeVolumeJets.RatioSlopeOn param (Cartan.Folded.roundSection moving rows) (Set.Iic left) bound)

end Cartan.Spec
