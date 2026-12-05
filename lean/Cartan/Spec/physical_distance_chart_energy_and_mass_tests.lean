import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- The calibrated chamber energy controls the chart H¹ norms on the radius-two balls and is controlled by their sum on the radius-one cover. Signed mass testing embeds the target trace space into the energy dual and depends only on the center trace. -/
def physical_distance_chart_energy_and_mass_tests : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (atlas : Cartan.PhysicalHessianEnergyCore.CenterAtlas k center) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0), Cartan.PhysicalHessianEnergyCore.AtlasEnergy atlas ∧ Cartan.PhysicalHessianEnergyCore.MassDual target

end Cartan.Spec
