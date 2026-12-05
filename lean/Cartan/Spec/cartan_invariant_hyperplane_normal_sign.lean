import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- If the unit section of a hyperplane is invariant, every Cartan group element preserves or negates its normal vector. -/
def cartan_invariant_hyperplane_normal_sign : Prop :=
  ∀ (k : ℕ) (normal : Cartan.Vec (k + 6)), normal ≠ 0 → Cartan.Polar.Invariant k {point : Cartan.Sphere (k + 5) | inner ℝ normal point.val = 0} → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin k) ℝ), Cartan.act rotation orthogonal normal = normal ∨ Cartan.act rotation orthogonal normal = -normal

end Cartan.Spec
