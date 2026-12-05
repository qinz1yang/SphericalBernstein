import Cartan.Spec.folded_sharp_intrinsic_from_height
import Cartan.Spec.folded_sharp_doubled_level_presentation
import Cartan.Spec.folded_sharp_level_preliminary_angle
import Cartan.Spec.folded_sharp_level_binding_decay
import Cartan.Spec.folded_sharp_parallel_trace_bounds
import Cartan.Spec.folded_sharp_prescribed_trace_bounds
import Cartan.Spec.folded_sharp_level_meridian_readout
import Cartan.Proof.intrinsic_angular_slope_maximum_estimate

namespace Cartan.Glue

theorem folded_sharp_intrinsic_from_height :
    Cartan.Spec.folded_sharp_doubled_level_presentation →
    Cartan.Spec.folded_sharp_level_preliminary_angle →
    Cartan.Spec.folded_sharp_level_binding_decay →
    Cartan.Spec.folded_sharp_parallel_trace_bounds →
    Cartan.Spec.folded_sharp_prescribed_trace_bounds →
    Cartan.Spec.folded_sharp_level_meridian_readout →
    Cartan.Spec.folded_sharp_intrinsic_from_height := by
  intro present preliminary atBinding parallelData prescribedData readout moving dim dimension param
    forces buffered cylinder
  obtain ⟨cutoff, positive, common⟩ :=
    (present moving dim dimension buffered cylinder).and <|
    (preliminary moving dim dimension buffered cylinder).and <|
    (atBinding moving dim dimension buffered cylinder).and <|
    (parallelData moving dim dimension forces buffered cylinder).and
    (prescribedData moving dim dimension forces buffered cylinder)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap small time inTime map height solution gate heightBound
  obtain ⟨presentAt, preliminaryAt, bindingAt, parallelAt, prescribedAt⟩ := common rows force prepared
  obtain ⟨graph, chart, drift⟩ := presentAt time inTime map height solution gate
  have gateBounds := preliminaryAt height solution.odd gate graph chart (182 / 10 ^ 10) heightBound
  have decay := bindingAt time inTime map height solution gate graph chart
  obtain ⟨centerTrace, quotient, centerReg, quotientReg, _, geometric, parallel⟩ := parallelAt height graph chart
  obtain ⟨prescribed, prescribedReg, forceBounds, equation⟩ :=
    prescribedAt small time inTime map height solution gate graph chart
  have tube : AngularCylinder.SlopeTubeBounds graph (AngularCylinder.radialDrift param)
      centerTrace quotient prescribed (1301 / 1000) (1201 / 100) 1537 97 24001 (1 / 2 ^ 30) (1 / 128) := by
    refine ⟨⟨centerReg, quotientReg, prescribedReg⟩, ?_, parallel, equation⟩
    intro point member unit
    obtain ⟨speed, curvature, thirdSize, traceSize, traceGrad, centerSize, centerGrad⟩ :=
      geometric point member unit
    obtain ⟨forceSize, forceGrad⟩ := forceBounds point member unit
    exact ⟨speed, curvature, thirdSize, traceSize, traceGrad, centerSize, forceSize, centerGrad, forceGrad⟩
  have closed : IsClosed graph.carrier := by rw [chart.carrier_eq]; exact isClosed_closure
  have slopes := Cartan.Proof.intrinsic_angular_slope_maximum_estimate 6 (by decide) graph
    (AngularCylinder.radialDrift param) centerTrace quotient prescribed (1301 / 1000) (1201 / 100)
    1537 97 24001 (1 / 2 ^ 30) (1 / 128) (182 / 10 ^ 10) 136 closed drift decay tube
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) gateBounds
  have paramPos : 0 < param := by
    have realDim : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  apply readout param paramPos sectionMap height graph chart
    (fun logq label valid => (heightBound logq label valid).trans_lt (by norm_num))
  intro point member
  refine (slopes point member).trans ?_
  have radical : Real.sqrt (2 * 97 * (182 / 10 ^ 10 : ℝ) ^ 2 +
      2 * (1 + 1301 / 1000) * (1 / 2 ^ 30) * (182 / 10 ^ 10)) ≤ 26 / 10 ^ 8 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith only [radical]

end Cartan.Glue
