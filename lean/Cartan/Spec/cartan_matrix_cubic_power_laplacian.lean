import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- The Euclidean Laplacian of each positive even power of the normalized determinant of the trace-free matrix frame is an explicit lower power times the fourth power of the radius. -/
def cartan_matrix_cubic_power_laplacian : Prop :=
  ∀ (n : ℕ) (point : Cartan.Vec 5), Laplacian.laplacian (fun x : Cartan.Vec 5 => Cartan.EquatorWeyl.cubic x ^ (2 * n + 2)) point = 9 * (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ‖point‖ ^ 4 * Cartan.EquatorWeyl.cubic point ^ (2 * n)

end Cartan.Spec
