import Cartan.Defs
import Cartan.Lib.AngularForcingDensities

namespace Cartan.Spec

/-- Integrating the local angular density rate by parts gives the signed residual functional, including at scale zero. -/
def angular_density_rate_residual_identity : Prop :=
  ∀ (d : ℝ), d ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → MeasureTheory.integral (Cartan.Axial.interiorAreaMeasure surface) (Cartan.Axial.angularDensityRate d surface normal speed) = Cartan.Axial.forcingFunctional d surface normal speed

end Cartan.Spec
