import Cartan.Defs
import Cartan.Lib.FoldedCayleyMatrixScalarChart

namespace Cartan.Spec

/-- Near each closed sample the parallel tube has a jointly twice continuously differentiable metric in source matrix hemisphere coordinates and the six-jet row parameter. This metric is positive definite at the fitted sample, and its nearby positive definite germs pull back to the actual Cayley metric germs for buffered rows at regular samples. -/
def folded_cayley_six_jet_hemisphere_metric_germ : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ site : Cartan.Coords 3, Cartan.FoldedCayleyMatrixScalarChart.closedSample site → ∃ family : Cartan.FoldedSixJetRowChart.Parameter → Cartan.FoldedCayleyMatrixScalarChart.MetricField, Cartan.FoldedCayleyMatrixScalarChart.MetricModel moving param site family

end Cartan.Spec
