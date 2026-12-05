import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- The parallel Jacobian of every sufficiently fine center is at least one half throughout the open correction band, uniformly in log radius and regular label. -/
def folded_volume_ratio_inner_lower : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ logq label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 → 1 / 2 ≤ Cartan.FoldedAngularSpliceAssembly.ratio param (Cartan.Folded.roundSection moving rows) logq label angle)

end Cartan.Spec
