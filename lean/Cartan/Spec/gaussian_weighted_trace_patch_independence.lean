import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- Vanishing of the Euclidean Gaussian weighted trace at a point is independent of the embedded patch and the choice of unit tangent normal. -/
def gaussian_weighted_trace_patch_independence : Prop :=
  ∀ (surface : Set (Cartan.Round.Space 6)) (point : Cartan.Round.Space 6) (patch other : Cartan.Round.Patch 5 6), patch.At surface point → other.At surface point → ∀ normal otherNormal : Cartan.Round.Space 6, ‖normal‖ = 1 → (∀ index, @inner ℝ _ _ (Cartan.Round.first patch.chart patch.base index) normal = 0) → ‖otherNormal‖ = 1 → (∀ index, @inner ℝ _ _ (Cartan.Round.first other.chart other.base index) otherNormal = 0) → (Cartan.Round.mean patch.chart patch.base normal + @inner ℝ _ _ point normal = 0 ↔ Cartan.Round.mean other.chart other.base otherNormal + @inner ℝ _ _ point otherNormal = 0)

end Cartan.Spec
