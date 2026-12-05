import Cartan.Spec.angular_parallel_weighted_trace_difference
import Cartan.Spec.angular_parallel_distance_gradient_germ
import Cartan.Spec.angular_parallel_meridian_label_lift
import Cartan.Spec.angular_parallel_principal_hessian_drop
import Cartan.Spec.angular_parallel_meridian_hessian_drop
import Cartan.Spec.angular_parallel_projected_frame_trace
import Cartan.Spec.angular_parallel_trace_coefficient_continuity

namespace Cartan.Glue

open Cartan.AngularCylinder

theorem angular_parallel_weighted_trace_difference :
    Cartan.Spec.angular_parallel_distance_gradient_germ →
    Cartan.Spec.angular_parallel_meridian_label_lift →
    Cartan.Spec.angular_parallel_principal_hessian_drop →
    Cartan.Spec.angular_parallel_meridian_hessian_drop →
    Cartan.Spec.angular_parallel_projected_frame_trace →
    Cartan.Spec.angular_parallel_trace_coefficient_continuity →
    Cartan.Spec.angular_parallel_weighted_trace_difference := by
  intro gradientGerm meridianLift principalDrop meridianDrop frameTrace coefficientContinuous
  intro dim tube drift base curvatures hbase hradius hprincipal hstretch
  have zeroInside : |(0 : ℝ)| < tube.radius := by simpa using tube.radius_pos
  have gradientAt := fun height (inside : |height| < tube.radius) =>
    gradientGerm dim tube base curvatures hbase hradius hprincipal height inside (hstretch height inside)
  have liftAt := fun height (inside : |height| < tube.radius) =>
    meridianLift dim tube base curvatures hbase hradius hprincipal height inside (hstretch height inside)
  have angular := principalDrop dim tube base curvatures hbase hradius hprincipal hstretch gradientAt
  have meridian := meridianDrop dim tube base curvatures hbase gradientAt liftAt
  have trace := fun height (inside : |height| < tube.radius) =>
    frameTrace dim tube drift base height hbase hprincipal.1 (gradientAt height inside).eq_of_nhds
  have traceIdentity (height : ℝ) (inside : |height| < tube.radius) :
      tube.traceAt drift base height = tube.traceAt drift base 0 +
        height * tube.traceCoefficient base curvatures height := by
    let shapeTerm := fun index : Fin dim =>
      (1 + curvatures index ^ 2) / (1 - curvatures index * Real.tan height)
    let speedTerm := fun index : Fin dim =>
      (angularDiff tube.normalSpeed base (EuclideanSpace.single index 1) ^ 2 /
        (1 + tube.normalSpeed base ^ 2)) / (1 - curvatures index * Real.tan height)
    have sliceSum : (∑ index, tube.sliceHessianDiagonal base 0 index) -
        (∑ index, tube.sliceHessianDiagonal base height index) = Real.tan height * ∑ index, shapeTerm index := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun index _ => angular height inside index)
    have timeTerm : tube.meridianHessianDiagonal base 0 - tube.meridianHessianDiagonal base height =
        Real.tan height * ∑ index, speedTerm index := meridian height inside
    have ratio : height * tanRatio height = Real.tan height := by
      by_cases atZero : height = 0
      · simp [atZero]
      · rw [tanRatio, if_neg atZero, mul_comm, div_mul_cancel₀ _ atZero]
    have coefficient : height * tube.traceCoefficient base curvatures height =
        Real.tan height * (∑ index, shapeTerm index) + Real.tan height * ∑ index, speedTerm index := by
      unfold AngularTube.traceCoefficient
      rw [← mul_assoc, ratio]
      simp only [shapeTerm, speedTerm, add_div, Finset.sum_add_distrib, mul_add]
    rw [trace height inside, trace 0 zeroInside, coefficient]
    linear_combination sliceSum + timeTerm
  refine ⟨traceIdentity, ?_⟩
  apply (coefficientContinuous dim tube base curvatures).continuousWithinAt.tendsto.congr'
  have small : ∀ᶠ height : ℝ in nhds 0, |height| < tube.radius :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds zeroInside
  have punctured : ∀ᶠ height : ℝ in nhdsWithin 0 ({0}ᶜ : Set ℝ), height ≠ 0 :=
    self_mem_nhdsWithin
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, punctured] with height inside nonzero
  rw [traceIdentity height inside, add_sub_cancel_left]
  field_simp [nonzero]

end Cartan.Glue
