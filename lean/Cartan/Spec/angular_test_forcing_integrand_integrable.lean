import Cartan.Defs
import Cartan.Lib.AxialAngularFlux

namespace Cartan.Spec

/-- Multiplying the force by an interior test and its angular and density factors gives an absolutely integrable function of the surface point. -/
def angular_test_forcing_integrand_integrable : Prop :=
  ∀ (scale : ℝ), scale ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → MeasureTheory.Integrable (Cartan.AngularResidual.forcingIntegrand scale surface normal speed) (Cartan.Axial.interiorAreaMeasure surface)

end Cartan.Spec
