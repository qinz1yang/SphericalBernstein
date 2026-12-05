import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- The fixed-height parallel differential and the unit angular ray convert any intrinsic slope bound below one into the stated center covector bound on a smooth height in the closed height gate. -/
def folded_sharp_center_slope_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ height, Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ bound : ℝ, 0 ≤ bound → bound < 1 → Cartan.FoldedSharpStripEstimates.GraphSlopeLE param sectionMap height bound → ∀ logq label, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → Real.sqrt (Cartan.SharpContinuation.slopeSq param sectionMap height logq label) ≤ (1 + 24 / 2 ^ 23) * bound / (1 - bound))

end Cartan.Spec
