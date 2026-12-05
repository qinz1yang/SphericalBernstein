import Cartan.Defs
import Cartan.Lib.EquatorDeformationFoot

namespace Cartan.Spec

/-- The projected deformation has a smooth local inverse at every initial equator point. The inverse extends to ambient target coordinates by normalized horizontal projection. -/
def cartan_equator_foot_local_inverse : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); (∀ point ∈ base, family (0, point) = point) → (∀ point ∈ base, ContDiffAt ℝ Cartan.Round.smoothOrder (fun arg : ℝ × Cartan.Vec (k + 6) => family (arg.1, Cartan.Polar.equatorFoot k arg.2)) (0, point)) → ∀ point ∈ base, Cartan.Polar.HasLocalEquatorFootInverse k family point

end Cartan.Spec
