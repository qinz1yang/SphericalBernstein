import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The two signed index comparisons persist at the smoothed center with cuts at ±255/65536. Along every scaled closed height jet the normalized angular area Hessian differs from the center form by at most the scale times the explicit third-derivative budget in center energy. -/
def folded_smoothed_chamber_hessian_budget : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.signedIndexBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.SharpContinuation.HessianBounds param (Cartan.Folded.roundSection moving rows))

end Cartan.Spec
