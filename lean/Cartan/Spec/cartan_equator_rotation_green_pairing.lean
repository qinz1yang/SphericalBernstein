import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- Integration by parts along horizontal plane rotations converts the quadratic energy into the negative pairing with any representative of the rotation Laplacian plus the dimension term on the equator. -/
def cartan_equator_rotation_green_pairing : Prop :=
  ∀ (k : ℕ) (field operatorValue : Cartan.Vec (k + 6) → ℝ), Cartan.area (Cartan.Polar.equator k) < ⊤ → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ 2 field point) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), operatorValue point = Cartan.Polar.equatorRotationLaplacian k field point + ((k : ℝ) + 4) * field point) → Cartan.Polar.equatorIntegral k (Cartan.Polar.equatorEnergyDensity k field) = -Cartan.Polar.equatorIntegral k (fun point => field point * operatorValue point)

end Cartan.Spec
