import Cartan.Defs
import Cartan.Spec.smooth_immersion_bochner_balance

namespace Cartan.Spec

/-- The compactly supported chart balance for smooth immersions extends to C² immersions and C² scalar fields by local approximation of their second derivatives. -/
def c2_immersion_bochner_balance : Prop :=
  Cartan.Spec.smooth_immersion_bochner_balance → ∀ (dim amb : ℕ) (domain : Set (Cartan.Vec dim)) (chart : Cartan.Vec dim → Cartan.Vec amb) (field : Cartan.Vec dim → ℝ) (scale trace : ℝ), IsOpen domain → ContDiffOn ℝ 2 chart domain → (∀ base ∈ domain, Function.Injective (fderiv ℝ chart base)) → ContDiffOn ℝ 2 field domain → Cartan.ClosedBochnerChart.ChartBalance chart domain field scale trace

end Cartan.Spec
