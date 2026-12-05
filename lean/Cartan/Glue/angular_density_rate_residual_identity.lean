import Cartan.Spec.angular_density_rate_residual_identity
import Cartan.Spec.angular_compact_weight_euler_scalar
import Cartan.Spec.angular_rate_velocity_trace
import Cartan.Spec.angular_velocity_trace_flux_balance
import Cartan.Spec.angular_residual_flux_regular
import Cartan.Spec.angular_interior_tangent_divergence_integral
import Cartan.Spec.angular_test_forcing_integrand_integrable

namespace Cartan.Glue

open Cartan.Axial Cartan.AngularResidual MeasureTheory

theorem angular_density_rate_residual_identity :
    Cartan.Spec.angular_compact_weight_euler_scalar →
    Cartan.Spec.angular_rate_velocity_trace →
    Cartan.Spec.angular_velocity_trace_flux_balance →
    Cartan.Spec.angular_residual_flux_regular →
    Cartan.Spec.angular_interior_tangent_divergence_integral →
    Cartan.Spec.angular_test_forcing_integrand_integrable →
    Cartan.Spec.angular_density_rate_residual_identity := by
  intro hscalar hrate hbalance hflux hdiv hforcing scale hscale surface normal hcompact hreflected speed htest
  obtain ⟨hsmooth, htangent, hsupport⟩ := hflux scale hscale surface normal hreflected speed htest
  obtain ⟨hdivInt, hzero⟩ := hdiv surface normal hcompact hreflected (flux scale normal speed)
    hsmooth htangent hsupport
  have hforceInt := hforcing scale hscale surface normal hcompact hreflected speed htest
  have hmeas : MeasurableSet (Cartan.Axial.interior surface) := by
    change MeasurableSet (surface ∩ (fun point : Cartan.Sphere 6 => point.val (Fin.last 6)) ⁻¹' Set.Ioo 0 1)
    exact hcompact.isClosed.measurableSet.inter (isOpen_Ioo.preimage (by fun_prop)).measurableSet
  change _ = -(∫ point, forcingIntegrand scale surface normal speed point ∂(interiorAreaMeasure surface))
  calc
    _ = ∫ point, surfaceTrace surface (flux scale normal speed) point - forcingIntegrand scale surface normal speed point
          ∂(interiorAreaMeasure surface) := by
      apply integral_congr_ae
      apply ae_restrict_of_forall_mem hmeas
      intro point hpoint
      exact (hrate scale hscale surface normal hreflected speed htest point hpoint).trans
        (hbalance hscalar scale hscale surface normal hreflected speed htest point hpoint)
    _ = _ := by rw [integral_sub hdivInt hforceInt, hzero, zero_sub]

end Cartan.Glue
