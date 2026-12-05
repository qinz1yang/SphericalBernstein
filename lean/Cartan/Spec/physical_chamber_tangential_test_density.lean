import Cartan.Defs
import Cartan.Lib.PhysicalCenterHausdorffEnergy

namespace Cartan.Spec

/-- The squared test value plus the squared tangential gradient is continuous on the center, rotation-invariant and reflection-even. Its calibrated section integral equals the frozen chamber energy. -/
def physical_chamber_tangential_test_density : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ test : Cartan.PhysicalHessianEnergyCore.Test k center, let field := Cartan.PhysicalCenterHausdorffEnergy.testDensity test; ContinuousOn field (Cartan.PhysicalDistanceSchauder.centerSet k center) ∧ (∀ rotation orthogonal point, point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center → field (Cartan.act rotation orthogonal point) = field point) ∧ (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, field (Cartan.reflection k point) = field point) ∧ Cartan.PhysicalHessianEnergyCore.energySq test = Cartan.PhysicalDistanceMassForms.weightedIntegral k center (Cartan.PhysicalDistanceHomotopy.sectionHeight k center field)

end Cartan.Spec
