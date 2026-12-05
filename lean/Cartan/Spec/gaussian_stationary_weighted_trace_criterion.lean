import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- For a regular Euclidean hypersurface of dimension five, the frozen compactly supported Gaussian chart tests are equivalent to vanishing of the Gaussian weighted trace in every patch. -/
def gaussian_stationary_weighted_trace_criterion : Prop :=
  ∀ surface : Set (Cartan.Round.Space 6), Cartan.Round.Regular 5 surface → (Cartan.Axial.GaussianStationary surface ↔ ∀ (point : Cartan.Round.Space 6) (patch : Cartan.Round.Patch 5 6), patch.At surface point → ∀ normal : Cartan.Round.Space 6, ‖normal‖ = 1 → (∀ index, @inner ℝ _ _ (Cartan.Round.first patch.chart patch.base index) normal = 0) → Cartan.Round.mean patch.chart patch.base normal + @inner ℝ _ _ point normal = 0)

end Cartan.Spec
