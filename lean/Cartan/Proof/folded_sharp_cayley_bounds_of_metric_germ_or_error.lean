import Cartan.Spec.folded_sharp_cayley_bounds_of_metric_germ_or_error

namespace Cartan.Proof

open Filter Topology FoldedSharpDistanceCharts
open scoped Matrix.Norms.Frobenius

private theorem cayley_coordinateDeriv_germ {left right : Coords 6 → SqMat 6} {coord : Coords 6}
    (same : left =ᶠ[𝓝 coord] right) : coordinateDeriv left =ᶠ[𝓝 coord] coordinateDeriv right := by
  filter_upwards [same.eventuallyEq_nhds] with point near
  funext axis
  have continuous : Continuous (Function.update point axis) :=
    continuous_const.update axis continuous_id
  have along : Tendsto (Function.update point axis) (𝓝 (point axis)) (𝓝 point) := by
    simpa only [Function.update_eq_self] using continuous.tendsto (point axis)
  exact (near.comp_tendsto along).deriv_eq

private theorem cayley_height_germ {left right : Coords 6 → SqMat 6} {coord : Coords 6}
    (same : left =ᶠ[𝓝 coord] right) :
    heightHessian left coord = heightHessian right coord ∧
      heightThirdSq left coord = heightThirdSq right coord := by
  have connection : christoffel left =ᶠ[𝓝 coord] christoffel right := by
    filter_upwards [same, cayley_coordinateDeriv_germ same] with point value derivative
    funext upper first second
    simp only [christoffel, value, derivative]
  have hessian : heightHessian left =ᶠ[𝓝 coord] heightHessian right := by
    filter_upwards [connection] with point equality
    simp only [heightHessian, equality]
  have third : heightThird left coord = heightThird right coord := by
    funext axis first second
    simp only [heightThird, (cayley_coordinateDeriv_germ hessian).self_of_nhds,
      connection.self_of_nhds, hessian.self_of_nhds]
  exact ⟨hessian.self_of_nhds, by simp only [heightThirdSq, same.self_of_nhds, third]⟩

theorem folded_sharp_cayley_bounds_of_metric_germ_or_error :
    Cartan.Spec.folded_sharp_cayley_bounds_of_metric_germ_or_error := by
  intro fitted prepared coord bounds comparison positive
  have nonneg (weights : Coords 6) : 0 ≤ quadratic (prepared coord) weights := by
    simpa only [quadratic, star_trivial] using positive.posSemidef.dotProduct_mulVec_nonneg weights
  obtain ⟨speedError, thirdError, tests⟩ := comparison.symm.elim id (fun same => by
    obtain ⟨hessian, third⟩ := cayley_height_germ same
    refine ⟨?_, ?_, fun weights => ?_⟩
    · rw [same.self_of_nhds, sub_self, abs_zero]
      norm_num
    · rw [third, sub_self, abs_zero]
      norm_num
    · have allowance : 0 ≤ 1 / 2000 * quadratic (prepared coord) weights :=
        mul_nonneg (by norm_num) (nonneg weights)
      constructor <;> simpa only [← same.self_of_nhds, ← hessian, sub_self, abs_zero] using allowance)
  refine ⟨?_, fun weights => ?_, ?_⟩
  · linarith only [bounds.speed_sq, (abs_le.mp speedError).2]
  · obtain ⟨metricError, hessianError⟩ := tests weights
    obtain ⟨lower, upper⟩ := abs_le.mp (bounds.hessian weights)
    obtain ⟨lowerError, upperError⟩ := abs_le.mp hessianError
    apply abs_le.mpr
    constructor <;> linarith only [lower, upper, lowerError, upperError,
      (abs_le.mp metricError).2, nonneg weights]
  · linarith only [bounds.third_sq, (abs_le.mp thirdError).2]

end Cartan.Proof
