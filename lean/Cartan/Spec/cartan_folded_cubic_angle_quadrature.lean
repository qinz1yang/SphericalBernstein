import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- The even moments determine integration of every continuous test of the folded determinant angle. Its density on the half interval is three times the direction mass times cos(3 angle). -/
def cartan_folded_cubic_angle_quadrature : Prop :=
  ∀ mass : ℝ, 0 < mass → (∀ n : ℕ, Cartan.EquatorWeyl.directionIntegral 5 (fun point => Cartan.EquatorWeyl.cubic point.val ^ (2 * n)) = mass / (2 * (n : ℝ) + 1)) → ∀ test : ℝ → ℝ, ContinuousOn test (Set.Icc 0 (Real.pi / 6)) → Cartan.EquatorWeyl.directionIntegral 5 (fun point => test (Cartan.EquatorWeyl.foldedAngle point.val)) = (3 * mass) * ∫ angle in (0 : ℝ)..(Real.pi / 6), Real.cos (3 * angle) * test angle

end Cartan.Spec
