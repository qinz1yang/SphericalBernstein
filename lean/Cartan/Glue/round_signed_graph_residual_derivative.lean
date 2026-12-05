import Cartan.Spec.round_signed_graph_residual_derivative
import Cartan.Spec.round_graph_defect_patch_gluing
import Cartan.Spec.round_graph_defect_smooth_jet_model
import Cartan.Spec.round_collar_jet_symbol_superposition
import Cartan.Spec.round_graph_defect_signed_descent
import Cartan.Spec.round_graph_defect_height_linearization
import Cartan.Spec.round_graph_defect_trace_zero_iff

namespace Cartan.Glue

theorem round_signed_graph_residual_derivative :
    Cartan.Spec.round_graph_defect_patch_gluing →
    Cartan.Spec.round_graph_defect_smooth_jet_model →
    Cartan.Spec.round_collar_jet_symbol_superposition →
    Cartan.Spec.round_graph_defect_signed_descent →
    Cartan.Spec.round_graph_defect_height_linearization →
    Cartan.Spec.round_graph_defect_trace_zero_iff →
    Cartan.Spec.round_signed_graph_residual_derivative := by
  intro patchGluing jetModel superposition signedDescent linearization zeroTest
  intro dim surface normal force time geometry forcing collar
  obtain ⟨values, patchValues⟩ :=
    patchGluing dim surface normal force time geometry.closed geometry.unit collar
  obtain ⟨symbol, smoothSymbol, agrees⟩ :=
    jetModel dim surface normal force time geometry.closed geometry.unit forcing.1 collar values patchValues
  obtain ⟨ambient, smoothAmbient, extendsValues⟩ :=
    superposition dim surface collar time symbol values smoothSymbol agrees
  obtain ⟨residual, regular, represents⟩ :=
    signedDescent dim surface normal force time geometry forcing collar values ambient patchValues
      smoothAmbient extendsValues
  refine ⟨residual, regular, linearization dim surface normal force time geometry.unit forcing.1
    collar residual regular represents, ?_⟩
  have inclusion : Continuous (fun pair : unitInterval × collar.sections 2 => ((pair.1 : ℝ), pair.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(inclusion.continuousAt (x := (time, 0))).tendsto.eventually represents] with pair atPair
  exact zeroTest dim surface normal force pair.1 geometry collar pair.2 (residual ((pair.1 : ℝ), pair.2)) atPair

end Cartan.Glue
