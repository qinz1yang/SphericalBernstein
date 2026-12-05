import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- For an injective spherical parametrization with an orthogonal unit normal, weak bilateral support with constant 49 makes its normal rays injective on the open strip of radius arctan(1/49). -/
def round_bilateral_support_ray_injective : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Function.Injective base → (∀ point ∈ Cartan.Round.inSpace (Set.range base), ‖normal point‖ = 1 ∧ inner ℝ point (normal point) = 0) → (∀ first second : Cartan.Sphere (k + 4), let point := (base first).val; let chord := (base second).val - point; 2 * |inner ℝ (normal point) chord| ≤ 49 * ‖chord‖ ^ 2) → Set.InjOn (Cartan.PhysicalSignedTube.rayMap base normal) {pair : Cartan.Sphere (k + 4) × ℝ | |pair.2| < Real.arctan (1 / 49)}

end Cartan.Spec
