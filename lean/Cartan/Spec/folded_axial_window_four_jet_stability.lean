import Cartan.Defs
import Cartan.Lib.FoldedAxialTraceWindow

namespace Cartan.Spec

/-- On a compact log-radius window, the prepared meridian and its spatial derivatives through order four converge uniformly to the fitted meridian, including at both closed labels. -/
def folded_axial_window_four_jet_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ left : ℝ, left < Real.log (3 / 8) → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.FoldedAxialTraceWindow.FourJets (Cartan.angularSlice moving param) (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) left tolerance)

end Cartan.Spec
