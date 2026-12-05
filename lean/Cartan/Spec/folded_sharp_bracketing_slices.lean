import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- Small center energy gives a uniformly low slice on each side of every core time, within cylinder time 1/128. The height bound on both whole signed slices is 3526 divided by ten to the twelfth power. -/
def folded_sharp_bracketing_slices : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => Cartan.SharpContinuation.energySq param sectionMap height ≤ (94 / 10 ^ 15) ^ 2 → Cartan.FoldedSharpStripEstimates.BracketingHeightSlices param height (3526 / 10 ^ 12)))

end Cartan.Spec
