import Cartan.Defs
import Cartan.Lib.AngularForcingDensities

namespace Cartan.Spec

/-- The coefficient-eight majorant and integrability of the budget and test densities imply the squared forcing estimate against weighted test mass. -/
def angular_forcing_weighted_cauchy : Prop :=
  ∀ (d : ℝ), d ∈ Set.Icc 0 1 → (∀ y b : ℝ, y ∈ Set.Icc 0 1 → y ^ 2 + b ^ 2 ≤ 1 → Cartan.Axial.compactWeight d y b ≤ 8 * Cartan.Axial.normalLength d b * y ^ 3) → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → MeasureTheory.Integrable (Cartan.Axial.forcingBudgetDensity d surface normal) (Cartan.Axial.interiorAreaMeasure surface) → ∀ speed, MeasureTheory.Integrable (Cartan.Axial.testMassDensity d normal speed) (Cartan.Axial.interiorAreaMeasure surface) → Cartan.Axial.forcingFunctional d surface normal speed ^ 2 ≤ Cartan.Axial.forcingBudget d surface normal * MeasureTheory.integral (Cartan.Axial.interiorAreaMeasure surface) (Cartan.Axial.testMassDensity d normal speed)

end Cartan.Spec
