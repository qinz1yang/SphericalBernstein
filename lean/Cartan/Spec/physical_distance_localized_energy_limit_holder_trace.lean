import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- An energy-Cauchy sequence satisfying a localized elliptic weak equation with signed one-eighth Hölder load has an energy limit represented in the signed order-two trace space. -/
def physical_distance_localized_energy_limit_holder_trace : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas k center) (form : Cartan.PhysicalHessianEnergyCore.Form (Cartan.PhysicalHessianEnergyCore.Test k center)) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (rhs : Cartan.PhysicalDistanceHomotopy.Height k) (sequence : ℕ → Cartan.PhysicalHessianEnergyCore.Test k center), Cartan.PhysicalHessianEnergyCore.AtlasEnergy atlas → Cartan.PhysicalHessianEnergyCore.Localizes atlas form → Cartan.PhysicalDistanceSchauder.SignedTrace k center rhs → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 0 rhs → Cartan.PhysicalHessianEnergyCore.EnergyCauchy Cartan.PhysicalHessianEnergyCore.energySq sequence → (∀ test, Filter.Tendsto (fun index => form (sequence index) test) Filter.atTop (nhds (Cartan.PhysicalDistanceSchauder.massPair k center rhs test.val))) → ∃ field : strong.Carrier, Cartan.PhysicalHessianEnergyCore.EnergyLimit Cartan.PhysicalHessianEnergyCore.energySq sequence (Cartan.PhysicalHessianEnergyCore.asTest strong field)

end Cartan.Spec
