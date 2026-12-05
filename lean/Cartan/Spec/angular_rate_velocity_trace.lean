import Cartan.Defs
import Cartan.Lib.AxialAngularFlux

namespace Cartan.Spec

/-- Differentiating the moving chart at time zero gives the tangential trace of the angular velocity and the derivative of the axial normal component. Their weighted sum is the local material rate. -/
def angular_rate_velocity_trace : Prop :=
  ∀ (scale : ℝ), scale ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → ∀ point ∈ Cartan.Axial.interior surface, Cartan.Axial.angularDensityRate scale surface normal speed point = Cartan.AngularResidual.materialRate scale surface normal speed point

end Cartan.Spec
