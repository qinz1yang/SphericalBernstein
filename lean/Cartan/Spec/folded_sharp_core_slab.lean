import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- Quadratic comparison on each short prescribed graph slab turns a two-sided slice bound into a height bound on the closed core, including its two end radii. -/
def folded_sharp_core_slab : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ boundary : ℝ, 0 ≤ boundary → Cartan.FoldedSharpStripEstimates.BracketingHeightSlices param height boundary → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Icc (3 / 8) 11) ((33 / 32) * boundary + (1 / 2 ^ 30) / 1024)))

end Cartan.Spec
