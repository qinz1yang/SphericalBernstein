import Cartan.Defs
import Cartan.Lib.AngularForcingMeasure

namespace Cartan.Spec

/-- The normalized compact area density has a uniform polynomial majorant for every real scale from zero to one. On regular angular slices the actual first area variation has the stated forcing density and its squared energy-dual norm is at most the weighted residual budget, including at the Gaussian endpoint. -/
def cartan_angular_forcing_weight : Prop :=
  ((3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) < 8) ∧ ∀ d : ℝ, d ∈ Set.Icc 0 1 → (∀ y b : ℝ, y ∈ Set.Icc 0 1 → y ^ 2 + b ^ 2 ≤ 1 → Cartan.Axial.compactWeight d y b ≤ (3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) * Cartan.Axial.normalLength d b * y ^ 3) ∧ ∀ (surface : Set (Cartan.Sphere 6)) normal, IsCompact surface → Cartan.Axial.Reflected surface normal → (∀ k : ℕ, 4 ≤ k → Cartan.Axial.LiftGeometry k surface normal) → ∀ speed, Cartan.Axial.InteriorTest surface normal speed → HasDerivAt (Cartan.Axial.angularAreaChange d surface normal speed) (Cartan.Axial.forcingFunctional d surface normal speed) 0 ∧ Cartan.Axial.forcingFunctional d surface normal speed ^ 2 ≤ Cartan.Axial.forcingBudget d surface normal * Cartan.Axial.energySquared d surface normal speed

end Cartan.Spec
