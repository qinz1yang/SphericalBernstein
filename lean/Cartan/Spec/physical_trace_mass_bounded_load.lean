import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- The mixed chamber mass defines a bilinear load independent of the target representative. Its squared value is bounded by the nonnegative squared target mass times the test energy. -/
def physical_trace_mass_bounded_load : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0, ∃ load : target.Carrier →ₗ[ℝ] Cartan.PhysicalHessianEnergyCore.Test k center →ₗ[ℝ] ℝ, (∀ value field, Set.EqOn (target.rep value) field (Cartan.PhysicalDistanceSchauder.centerSet k center) → ∀ test, load value test = Cartan.PhysicalDistanceSchauder.massPair k center field test.val) ∧ (∀ value, 0 ≤ Cartan.PhysicalDistanceSchauder.massPair k center (target.rep value) (target.rep value)) ∧ ∀ value test, (load value test) ^ 2 ≤ Cartan.PhysicalDistanceSchauder.massPair k center (target.rep value) (target.rep value) * Cartan.PhysicalHessianEnergyCore.energySq test

end Cartan.Spec
