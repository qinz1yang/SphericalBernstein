import Cartan.Defs
import Cartan.Lib.SignedSphericalVariation

namespace Cartan.Spec

/-- For axial dimension at least two, a nonzero normal preserved up to sign by the Cartan action cuts out the scalar equator. -/
def cartan_normal_sign_forces_scalar_equator : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ normal : Cartan.Vec (k + 6), normal ≠ 0 → (∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin k) ℝ), Cartan.act rotation orthogonal normal = normal ∨ Cartan.act rotation orthogonal normal = -normal) → {point : Cartan.Sphere (k + 5) | inner ℝ normal point.val = 0} = Cartan.Polar.equator k

end Cartan.Spec
