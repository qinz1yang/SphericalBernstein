import Cartan.Defs
import Cartan.Lib.PhysicalCenterHausdorffEnergy

namespace Cartan.Spec

/-- Comparison to the intrinsic squared H¹ norm gives nonnegativity, detection of zero traces, the radius-two restriction estimate and the radius-one finite-cover estimate for the supplied atlas. -/
def physical_intrinsic_energy_atlas_bounds : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas k center) (lower upper : ℝ), 0 < lower → 0 < upper → (∀ test : Cartan.PhysicalHessianEnergyCore.Test k center, let integral := Cartan.PhysicalCenterHausdorffEnergy.centerIntegral k center (Cartan.PhysicalCenterHausdorffEnergy.testDensity test); lower * integral ≤ Cartan.PhysicalHessianEnergyCore.energySq test ∧ Cartan.PhysicalHessianEnergyCore.energySq test ≤ upper * integral) → Cartan.PhysicalHessianEnergyCore.AtlasEnergy atlas

end Cartan.Spec
