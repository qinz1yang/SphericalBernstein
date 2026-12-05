import Cartan.Defs
import Cartan.Lib.ClosedBochnerChart

namespace Cartan.Spec

/-- On a smooth Euclidean immersion, the Bochner and Gauss identities and two integrations by parts give the exact Gram-volume balance for an intrinsic C³ scalar field and a compactly supported C² test. -/
def smooth_immersion_bochner_balance : Prop :=
  ∀ (dim amb : ℕ) (domain : Set (Cartan.Vec dim)) (chart : Cartan.Vec dim → Cartan.Vec amb) (field : Cartan.Vec dim → ℝ) (scale trace : ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder chart domain → (∀ base ∈ domain, Function.Injective (fderiv ℝ chart base)) → ContDiffOn ℝ 3 field domain → Cartan.ClosedBochnerChart.ChartBalance chart domain field scale trace

end Cartan.Spec
