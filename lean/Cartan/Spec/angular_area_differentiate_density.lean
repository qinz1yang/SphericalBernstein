import Cartan.Defs
import Cartan.Lib.AngularForcingDensities

namespace Cartan.Spec

/-- For a regular interior test, differentiation of the actual angular area change gives the integral of its chart density derivative divided by the base area element. -/
def angular_area_differentiate_density : Prop :=
  ∀ (d : ℝ), d ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → HasDerivAt (Cartan.Axial.angularAreaChange d surface normal speed) (MeasureTheory.integral (Cartan.Axial.interiorAreaMeasure surface) (Cartan.Axial.angularDensityRate d surface normal speed)) 0

end Cartan.Spec
