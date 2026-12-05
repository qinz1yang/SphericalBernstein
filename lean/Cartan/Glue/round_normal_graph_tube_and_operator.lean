import Cartan.Spec.round_normal_graph_tube_and_operator
import Cartan.Spec.round_normal_tube_local_coordinates
import Cartan.Spec.round_normal_tube_compact_gluing
import Cartan.Spec.round_normal_tube_ambient_height_extension
import Cartan.Spec.round_normal_tube_graph_symbol_posdef
import Cartan.Spec.round_graph_trace_hessian_difference
import Cartan.Spec.round_graph_trace_jacobi_at_zero

namespace Cartan.Glue

theorem round_normal_graph_tube_and_operator :
    Cartan.Spec.round_normal_tube_local_coordinates →
    Cartan.Spec.round_normal_tube_compact_gluing →
    Cartan.Spec.round_normal_tube_ambient_height_extension →
    Cartan.Spec.round_normal_tube_graph_symbol_posdef →
    Cartan.Spec.round_graph_trace_hessian_difference →
    Cartan.Spec.round_graph_trace_jacobi_at_zero →
    Cartan.Spec.round_normal_graph_tube_and_operator := by
  intro localCoordinates compactGluing ambientExtension positiveSymbol hessianDifference jacobiDerivative
  intro dim dimPositive surface normal closed unit
  obtain ⟨outer, outerPositive, tubes⟩ := compactGluing dim surface normal closed unit
    (localCoordinates dim dimPositive surface normal closed.2.2 unit)
  obtain ⟨radius, radiusPositive, radiusBound, ambient⟩ :=
    ambientExtension dim surface normal outer closed unit outerPositive (tubes outer outerPositive le_rfl)
  have tube := tubes radius radiusPositive radiusBound
  refine ⟨radius, radiusPositive, tube, ambient, ?_⟩
  intro point patch atPoint
  refine ⟨?_, jacobiDerivative dim dimPositive surface normal unit point patch atPoint⟩
  intro height smoothHeight smallHeight
  refine ⟨positiveSymbol dim surface normal radius unit tube point patch atPoint height smoothHeight smallHeight, ?_⟩
  obtain ⟨domain, baseMem, param⟩ := atPoint.2
  exact hessianDifference dim (dim + 2) patch.chart (normal ∘ patch.chart) patch.base
    (param.2.1.contDiffAt (param.1.mem_nhds baseMem)) (unit.1 point patch atPoint) height smoothHeight

end Cartan.Glue
