import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- Reflection of the label and offset of a round section preserves all three bounds at regular positive definite Cayley samples. -/
def folded_sharp_cayley_tensor_bounds_reflection : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param logq label amplitude speed curvature thirdSize : ℝ), label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); let metric := Cartan.tubeMetric points param; (metric ![logq, label, amplitude, 0, 0, 0]).PosDef → Cartan.FoldedSharpDistanceCharts.BoundsAt metric ![logq, label, amplitude, 0, 0, 0] speed curvature thirdSize → Cartan.FoldedSharpDistanceCharts.BoundsAt metric ![logq, -label, -amplitude, 0, 0, 0] speed curvature thirdSize

end Cartan.Spec
