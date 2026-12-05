import Cartan.Spec.round_signed_holder_fredholm_inverse
import Cartan.Spec.round_signed_collar_smooth_load_approximation
import Cartan.Spec.round_signed_jacobi_smooth_load_l2_solve
import Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate
import Cartan.Spec.round_collar_schauder_l2_remainder
import Cartan.Spec.round_collar_jacobi_bounded_image_limit

namespace Cartan.Glue

theorem round_signed_holder_fredholm_inverse :
    Cartan.Spec.round_signed_collar_smooth_load_approximation →
    Cartan.Spec.round_signed_jacobi_smooth_load_l2_solve →
    Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate →
    Cartan.Spec.round_collar_schauder_l2_remainder →
    Cartan.Spec.round_collar_jacobi_bounded_image_limit →
    Cartan.Spec.round_signed_holder_fredholm_inverse := by
  intro approximate smoothSolve schauder interpolate passToLimit
  intro dim surface normal force time geometry signedForce collar operator action kernel
  obtain ⟨massConstant, massNonneg, solve⟩ :=
    smoothSolve dim surface normal force time geometry signedForce collar operator action kernel
  obtain ⟨chartConstant, chartPos, chartBound⟩ :=
    schauder dim surface normal force time geometry signedForce collar operator action
  obtain ⟨constant, nonneg, estimate⟩ :=
    interpolate dim surface geometry.closed collar operator chartConstant chartPos chartBound
  have surjective : Function.Surjective operator := by
    intro load
    obtain ⟨loads, bound, smooth, bounded, converge⟩ :=
      approximate dim surface geometry.invariantImage geometry.reflectedImage collar load
    choose heights regular equation mass using fun index => solve (loads index) (smooth index)
    apply passToLimit dim surface geometry.closed.2.2 normal force time collar operator action heights load
    · refine ⟨constant * (bound + massConstant * bound), fun index => ?_⟩
      have boundHeight := estimate (heights index) (regular index)
      rw [equation index] at boundHeight
      exact boundHeight.trans (mul_le_mul_of_nonneg_left (add_le_add (bounded index)
        ((mass index).trans (mul_le_mul_of_nonneg_left (bounded index) massNonneg))) nonneg)
    · simpa only [equation] using converge
  exact ⟨ContinuousLinearEquiv.ofBijective operator (LinearMap.ker_eq_bot'.2 kernel)
    (LinearMap.range_eq_top.2 surjective), rfl⟩

end Cartan.Glue
