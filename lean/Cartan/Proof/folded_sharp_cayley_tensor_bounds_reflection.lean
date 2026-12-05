import Cartan.Spec.folded_sharp_cayley_tensor_bounds_reflection
import Cartan.Lib.FoldedCayleyReflectedMetric
import Cartan.Lib.FoldedCayleyReflectedTensors

namespace Cartan.Proof

open FoldedCayleySignedCoordinates FoldedCayleyTensorCongruence

theorem folded_sharp_cayley_tensor_bounds_reflection :
    Cartan.Spec.folded_sharp_cayley_tensor_bounds_reflection := by
  intro moving rows param logq label amplitude speed curvature thirdSize _ points metric _ bounds
  have law : Transforms metric 1 := by
    intro point first second
    simpa only [one_mul] using FoldedCayleyReflectedMetric.metric_reflect moving rows param point first second
  rw [← reflect_center]
  exact FoldedCayleyReflectedTensors.bounds_reflect law bounds

end Cartan.Proof
