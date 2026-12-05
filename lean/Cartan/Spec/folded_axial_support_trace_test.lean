import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- At a signed supporting contact the signed solution-minus-trial trace has upper limit at most zero along some nearby regular points. This includes contacts at the collapsing axial orbit, the focal wall, and their intersection. -/
def folded_axial_support_trace_test : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; let trace := Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ value : ℝ × ℝ → ℝ, Cartan.FoldedAxialBarrierContact.ExtendsHeight height value → ∀ (amp : ℝ) (site : ℝ × ℝ), 0 < |amp| → |amp| ≤ 1 / 2 ^ 20 → Cartan.FoldedAxialBarrierContact.Supports value amp site → ∀ slack : ℝ, 0 < slack → ∃ logq label, Cartan.FoldedAxialBarrierContact.regular logq label ∧ dist (Real.exp logq, label) site < slack ∧ amp * (trace height logq label - trace (Cartan.FoldedAxialBarrierContact.trial amp) logq label) < slack))

end Cartan.Spec
