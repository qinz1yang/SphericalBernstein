import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- The normalized horizontal extension of a speed smooth along the equator agrees there with the speed and is ambiently twice continuously differentiable at each equator point. -/
def cartan_equator_normal_extension_regular : Prop :=
  ∀ (k : ℕ) (speed : Cartan.Vec (k + 6) → ℝ), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); let field := Cartan.EquatorChamber.normalExtension k speed; Cartan.Round.SmoothAlong (k + 4) base speed → Set.EqOn field speed base ∧ ∀ point ∈ base, ContDiffAt ℝ 2 field point

end Cartan.Spec
