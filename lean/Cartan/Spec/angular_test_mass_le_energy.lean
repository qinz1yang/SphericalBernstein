import Cartan.Defs
import Cartan.Lib.AngularForcingDensities

namespace Cartan.Spec

/-- An interior test has integrable weighted square, and its mass is bounded by its energy for the induced cylinder metric. -/
def angular_test_mass_le_energy : Prop :=
  ∀ (d : ℝ), d ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → MeasureTheory.Integrable (Cartan.Axial.testMassDensity d normal speed) (Cartan.Axial.interiorAreaMeasure surface) ∧ MeasureTheory.integral (Cartan.Axial.interiorAreaMeasure surface) (Cartan.Axial.testMassDensity d normal speed) ≤ Cartan.Axial.energySquared d surface normal speed

end Cartan.Spec
