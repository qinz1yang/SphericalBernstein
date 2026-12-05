import Cartan.Defs
import Cartan.Lib.AngularForcingDensities

namespace Cartan.Spec

/-- The polynomial residual density is integrable over the entire upper interior of a compact reflected center, and its budget is nonnegative. -/
def angular_budget_density_integrable : Prop :=
  ∀ (d : ℝ), d ∈ Set.Icc 0 1 → ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → MeasureTheory.Integrable (Cartan.Axial.forcingBudgetDensity d surface normal) (Cartan.Axial.interiorAreaMeasure surface) ∧ 0 ≤ Cartan.Axial.forcingBudget d surface normal

end Cartan.Spec
