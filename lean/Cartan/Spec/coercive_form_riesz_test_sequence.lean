import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- For an energy-bounded load on a real test space with a comparable positive semidefinite symmetric form, a sequence of tests represents its Riesz solution in the energy completion. Every test representative of the limit satisfies the original pairings. -/
def coercive_form_riesz_test_sequence : Prop :=
  ∀ (Space : Type) [AddCommGroup Space] [Module ℝ Space] (energy : Space → ℝ) (form : Cartan.PhysicalHessianEnergyCore.Form Space) (load : Space →ₗ[ℝ] ℝ), (∀ field, 0 ≤ energy field) → (∀ first second, form first second = form second first) → (∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ field, lower * energy field ≤ form field field ∧ form field field ≤ upper * energy field) → (∃ bound : ℝ, 0 ≤ bound ∧ ∀ field, (load field) ^ 2 ≤ bound * energy field) → ∃ sequence : ℕ → Space, Cartan.PhysicalHessianEnergyCore.EnergyCauchy energy sequence ∧ (∀ test, Filter.Tendsto (fun index => form (sequence index) test) Filter.atTop (nhds (load test))) ∧ ∀ value, Cartan.PhysicalHessianEnergyCore.EnergyLimit energy sequence value → ∀ test, form value test = load test

end Cartan.Spec
