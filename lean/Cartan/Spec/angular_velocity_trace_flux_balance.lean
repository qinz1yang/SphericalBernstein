import Cartan.Defs
import Cartan.Lib.AxialAngularFlux
import Cartan.Spec.angular_compact_weight_euler_scalar

namespace Cartan.Spec

/-- The spatial product rule for the tangential flux expresses the material rate as its divergence minus the forcing integrand, using the scalar coefficient identity. -/
def angular_velocity_trace_flux_balance : Prop :=
  Cartan.Spec.angular_compact_weight_euler_scalar → ∀ (scale : ℝ), scale ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → ∀ point ∈ Cartan.Axial.interior surface, Cartan.AngularResidual.materialRate scale surface normal speed point = Cartan.AngularResidual.surfaceTrace surface (Cartan.AngularResidual.flux scale normal speed) point - Cartan.AngularResidual.forcingIntegrand scale surface normal speed point

end Cartan.Spec
