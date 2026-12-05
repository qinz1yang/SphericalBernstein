import Cartan.Defs
import Cartan.Lib.PhysicalCenterHausdorffEnergy
import Cartan.Spec.cartan_equator_folded_weyl_integral

namespace Cartan.Spec

/-- Uniform positive multiples of the center Hausdorff integral bound the calibrated half-chamber integral of every nonnegative continuous rotation-invariant, reflection-even trace from below and above. -/
def physical_center_even_integral_comparison : Prop :=
  Cartan.Spec.cartan_equator_folded_weyl_integral → ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ field : Cartan.PhysicalDistanceHomotopy.Height k, ContinuousOn field (Cartan.PhysicalDistanceSchauder.centerSet k center) → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, 0 ≤ field point) → (∀ rotation orthogonal point, point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center → field (Cartan.act rotation orthogonal point) = field point) → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, field (Cartan.reflection k point) = field point) → let integral := Cartan.PhysicalCenterHausdorffEnergy.centerIntegral k center field; let chamber := Cartan.PhysicalDistanceMassForms.weightedIntegral k center (Cartan.PhysicalDistanceHomotopy.sectionHeight k center field); lower * integral ≤ chamber ∧ chamber ≤ upper * integral

end Cartan.Spec
