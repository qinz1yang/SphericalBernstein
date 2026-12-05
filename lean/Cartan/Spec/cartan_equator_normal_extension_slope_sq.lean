import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- At an equator point where the normalized extension is differentiable, the sum of squares of its horizontal rotation derivatives is its squared ambient differential norm. -/
def cartan_equator_normal_extension_slope_sq : Prop :=
  ∀ (k : ℕ) (speed : Cartan.Vec (k + 6) → ℝ) (point : Cartan.Vec (k + 6)), point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k) → let field := Cartan.EquatorChamber.normalExtension k speed; DifferentiableAt ℝ field point → Cartan.Polar.equatorSlopeSq k field point = ‖fderiv ℝ field point‖ ^ 2

end Cartan.Spec
