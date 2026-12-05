import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- The signed Hölder traces of orders two and zero on the compact center have Banach realizations with bounded ambient extension. The identity on traces gives a compact inclusion between them. -/
def physical_distance_signed_holder_inclusion : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∃ (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (inclusion : strong.Carrier →L[ℝ] target.Carrier), IsCompactOperator inclusion ∧ ∀ field, Set.EqOn (target.rep (inclusion field)) (strong.rep field) (Cartan.PhysicalDistanceSchauder.centerSet k center)

end Cartan.Spec
