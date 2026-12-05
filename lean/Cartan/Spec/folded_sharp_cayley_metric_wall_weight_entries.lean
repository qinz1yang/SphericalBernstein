import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- Every metric coefficient error is bounded by the prescribed tolerance times one wall-distance factor for each occurrence of the collapsing orbit direction. -/
def folded_sharp_cayley_metric_wall_weight_entries : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ window : Set ℝ, IsCompact window → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let prepared := Cartan.tubeMetric (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param; let fitted := Cartan.tubeMetric (Cartan.angularSlice moving param) param; ∀ logq label amplitude : ℝ, logq ∈ window → label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; let scale : Cartan.Coords 6 := fun index => if index = 5 then Real.pi / 6 - label else 1; ∀ row col : Fin 6, |fitted coord row col - prepared coord row col| ≤ tolerance * |scale row * scale col|)

end Cartan.Spec
