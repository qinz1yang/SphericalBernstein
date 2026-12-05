import Cartan.Spec.intrinsic_angular_slope_maximum_estimate
import Cartan.Spec.angular_slope_energy_attains_maximum
import Cartan.Spec.angular_slope_contact_normal_variation
import Cartan.Spec.angular_slope_trace_contact_lower_bound
import Cartan.Spec.angular_slope_punctured_bochner_inequality
import Cartan.Spec.angular_graph_axial_maximum_test
import Cartan.Spec.slope_energy_quadratic_absorption

namespace Cartan.Glue

theorem intrinsic_angular_slope_maximum_estimate :
    Cartan.Spec.angular_slope_energy_attains_maximum →
    Cartan.Spec.angular_slope_contact_normal_variation →
    Cartan.Spec.angular_slope_trace_contact_lower_bound →
    Cartan.Spec.angular_slope_punctured_bochner_inequality →
    Cartan.Spec.angular_graph_axial_maximum_test →
    Cartan.Spec.slope_energy_quadratic_absorption →
    Cartan.Spec.intrinsic_angular_slope_maximum_estimate := by
  intro attain normalEstimate traceEstimate bochner maximumTest absorb size hsize graph drift
    centerTrace quotient prescribed speed curvature thirdSize traceSize traceGrad force forceGrad
    height scale closed hdrift decay tube hspeed hcurvature hthird htrace htraceGrad hforce
    hforceSmall hforceGrad _ hscale hloss hheightScale bounds point hpoint
  obtain ⟨peak, hpeak, hmax⟩ := attain size graph scale ⟨point, hpoint⟩ closed
    (fun other hother => (bounds other hother).1) decay
  obtain ⟨hpositive, hheight, hslope⟩ := bounds peak hpeak
  have ambient := tube.ambient peak hpeak.1 hpeak.2.1
  have normalBounds := normalEstimate size graph peak scale curvature hpeak hpositive hslope
    ambient.2.1 ((mul_le_mul_of_nonneg_left hheight (sq_nonneg scale)).trans hheightScale) hmax
  have curvatureNonneg : 0 ≤ curvature := by linarith
  have contact := traceEstimate size graph centerTrace quotient prescribed peak speed curvature
    thirdSize traceSize traceGrad force forceGrad scale hpeak hpositive hslope curvatureNonneg
    hthird hforceSmall tube.regularity ambient normalBounds
  have comparison := bochner size hsize graph drift centerTrace quotient prescribed scale hdrift.1
    tube.regularity tube.parallel tube.equation
  have regular := comparison peak hpeak hpositive
  have nonpositive := maximumTest size hsize graph drift (graph.slopeEnergy scale)
    (graph.slopeBochnerLower centerTrace quotient prescribed scale) peak hdrift hpeak hpositive
    hslope regular.1 regular.2.1.continuousWithinAt hmax
    (fun other hother => (comparison other hother (bounds other hother).1).2.2)
  have energy := isMaxOn_iff.mp hmax point hpoint
  unfold Cartan.AngularCylinder.LevelGraph.slopeEnergy at energy
  have transfer : graph.slope point ^ 2 ≤ graph.slope peak ^ 2 + scale ^ 2 * graph.distance peak ^ 2 := by
    linarith [mul_nonneg (sq_nonneg scale) (sq_nonneg (graph.distance point))]
  have speedNonneg : 0 ≤ 1 + speed := by linarith
  have result := absorb (graph.slope point) (graph.slope peak) (graph.distance peak) height scale
    curvature traceGrad traceSize ((1 + speed) * force) ((1 + speed) * forceGrad + 3 * curvature * force)
    (traceSize + 4 * thirdSize + 17 * curvature ^ 2 + 3 * curvature) (Real.sqrt_nonneg _) hheight
    hscale curvatureNonneg htraceGrad htrace (mul_nonneg speedNonneg hforce)
    (add_nonneg (mul_nonneg speedNonneg hforceGrad) (by positivity)) hloss transfer
    (contact.trans nonpositive)
  simpa only [mul_assoc] using result

end Cartan.Glue
