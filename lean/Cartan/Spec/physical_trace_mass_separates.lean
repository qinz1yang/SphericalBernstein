import Cartan.Defs
import Cartan.Lib.PhysicalHessianEnergyCore

namespace Cartan.Spec

/-- A continuous signed center trace vanishes everywhere if every signed ambient C² test has zero chamber mass pairing with it. -/
def physical_trace_mass_separates : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ field : Cartan.PhysicalDistanceHomotopy.Height k, ContinuousOn field (Cartan.PhysicalDistanceSchauder.centerSet k center) → Cartan.PhysicalDistanceSchauder.SignedTrace k center field → (∀ test : Cartan.PhysicalHessianEnergyCore.Test k center, Cartan.PhysicalDistanceSchauder.massPair k center field test.val = 0) → Set.EqOn field 0 (Cartan.PhysicalDistanceSchauder.centerSet k center)

end Cartan.Spec
