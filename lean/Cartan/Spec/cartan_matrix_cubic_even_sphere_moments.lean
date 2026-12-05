import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- Given the Euclidean Laplacians of the even powers of the cubic, their direction integrals in five dimensions are the total direction mass divided by the exponent plus one. -/
def cartan_matrix_cubic_even_sphere_moments : Prop :=
  (∀ (n : ℕ) (point : Cartan.Vec 5), Laplacian.laplacian (fun x : Cartan.Vec 5 => Cartan.EquatorWeyl.cubic x ^ (2 * n + 2)) point = 9 * (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ‖point‖ ^ 4 * Cartan.EquatorWeyl.cubic point ^ (2 * n)) → ∃ mass : ℝ, 0 < mass ∧ ∀ n : ℕ, Cartan.EquatorWeyl.directionIntegral 5 (fun point => Cartan.EquatorWeyl.cubic point.val ^ (2 * n)) = mass / (2 * (n : ℝ) + 1)

end Cartan.Spec
