import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- There exists a positive mass shift making the area Hessian an isomorphism from signed C^{2,1/8} to signed C^{0,1/8}. -/
def physical_distance_shifted_hessian_inverse : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → ∀ (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (inclusion linearization : strong.Carrier →L[ℝ] target.Carrier), (∀ field, Set.EqOn (target.rep (inclusion field)) (strong.rep field) (Cartan.PhysicalDistanceSchauder.centerSet k center)) → Cartan.PhysicalDistanceSchauder.RepresentsHessian height strong target linearization → ∃ shift : ℝ, 0 < shift ∧ (linearization + shift • inclusion).IsInvertible

end Cartan.Spec
