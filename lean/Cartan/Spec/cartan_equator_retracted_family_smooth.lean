import Cartan.Defs
import Cartan.Lib.EquatorDeformationFoot

namespace Cartan.Spec

/-- Joint smoothness in each equator patch at time zero gives joint ambient smoothness there after spatial composition with normalized horizontal projection. -/
def cartan_equator_retracted_family_smooth : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); (∀ point (patch : Cartan.Round.Patch (k + 4) (k + 6)), patch.At base point → ContDiffAt ℝ Cartan.Round.smoothOrder (fun arg : ℝ × Cartan.Vec (k + 4) => family (arg.1, patch.chart arg.2)) (0, patch.base)) → ∀ point ∈ base, ContDiffAt ℝ Cartan.Round.smoothOrder (fun arg : ℝ × Cartan.Vec (k + 6) => family (arg.1, Cartan.Polar.equatorFoot k arg.2)) (0, point)

end Cartan.Spec
