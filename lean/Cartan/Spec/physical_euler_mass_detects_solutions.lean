import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- For a signed height, a target value representing its Euler variation is zero exactly when the height satisfies the weak equation. -/
def physical_euler_mass_detects_solutions : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k) (value : target.Carrier), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceSchauder.RepresentsEulerValue k center time height (target.rep value) → (value = 0 ↔ Cartan.PhysicalDistanceHomotopy.Solves k center time height)

end Cartan.Spec
