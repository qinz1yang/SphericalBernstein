import Cartan.Lib.AxialFocalWeightedEuler

noncomputable section

open Filter Topology

namespace Cartan.AxialEulerChange

open AxialFocalWeightedEuler

theorem fiber_change {raw : ℝ → ℝ → ℝ → ℝ} {density : Density} {point : Plane}
    {factor : ℝ} (positive : 0 < point.1)
    (identity : ∀ height : ℝ, |height| < width → ∀ velocity : Plane,
      raw height (point.1 * velocity.1) (-velocity.2) = point.1 * factor * density (point, height, velocity))
    {height : ℝ} (small : |height| < width) (velocity : Plane) :
    deriv (fun vel => raw height vel (-velocity.2)) (point.1 * velocity.1) =
      factor * (momentum density point height velocity).1 ∧
    deriv (raw height (point.1 * velocity.1)) (-velocity.2) =
      -(point.1 * factor * (momentum density point height velocity).2) ∧
    deriv (fun val => raw val (point.1 * velocity.1) (-velocity.2)) height =
      point.1 * factor * deriv (fun val => density (point, val, velocity)) height := by
  constructor
  · have same : (fun arg => (fun vel => raw height vel (-velocity.2)) (point.1 * arg)) =
        fun arg => point.1 * factor * density (point, height, arg, velocity.2) :=
      funext fun arg => identity height small (arg, velocity.2)
    have rate := congrArg (fun fn : ℝ → ℝ => deriv fn velocity.1) same
    dsimp only at rate
    rw [deriv_comp_mul_left point.1 (fun vel => raw height vel (-velocity.2)),
      deriv_const_mul_field, smul_eq_mul, mul_assoc] at rate
    exact mul_left_cancel₀ positive.ne' rate
  constructor
  · have same : (fun arg => (raw height (point.1 * velocity.1)) (-arg)) =
        fun arg => point.1 * factor * density (point, height, velocity.1, arg) :=
      funext fun arg => identity height small (velocity.1, arg)
    have rate := congrArg (fun fn : ℝ → ℝ => deriv fn velocity.2) same
    rw [deriv_comp_neg (raw height (point.1 * velocity.1)), deriv_const_mul_field] at rate
    exact neg_eq_iff_eq_neg.mp rate
  · have near : (fun val => raw val (point.1 * velocity.1) (-velocity.2)) =ᶠ[𝓝 height]
        fun val => point.1 * factor * density (point, val, velocity) := by
      filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const small] with val bound
      exact identity val bound velocity
    exact near.deriv_eq.trans (deriv_const_mul_field _)

end Cartan.AxialEulerChange
