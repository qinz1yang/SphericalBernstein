import Cartan.Spec.round_signed_graph_residual_derivative
import Cartan.Lib.SignedGraphHolderResidual

open Filter Topology

namespace Cartan.Proof

theorem round_signed_graph_residual_derivative : Cartan.Spec.round_signed_graph_residual_derivative := by
  intro dim surface normal force time hyp prescribed collar
  obtain ⟨residual, regular, reads⟩ := SignedGraphHolderResidual.residual_exists hyp prescribed collar (time : ℝ)
  refine ⟨residual, regular, SignedGraphResidualReadout.jacobi_of_readings hyp prescribed.1 collar time residual regular reads, ?_⟩
  have restrict : ContinuousAt (fun pair : unitInterval × collar.sections 2 => ((pair.1 : ℝ), pair.2)) (time, 0) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
  filter_upwards [restrict.tendsto.eventually reads] with pair formula
  exact SignedGraphResidualReadout.zero_test hyp collar pair.1 pair.2 _ formula

end Cartan.Proof
