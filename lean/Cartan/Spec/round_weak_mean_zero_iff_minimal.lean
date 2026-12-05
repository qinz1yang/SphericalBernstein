import Cartan.Defs
import Cartan.Lib.RoundHausdorffVariation
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- Smooth ambient test fields detect pointwise vanishing of the trace in every patch and every local unit normal. The chart area formula gives positive mass to the open set where a detecting bump is positive. -/
def round_weak_mean_zero_iff_minimal : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → (Cartan.Round.WeakMeanZero surface ↔ Cartan.Round.Minimal (k + 4) (Cartan.Round.inSpace surface))

end Cartan.Spec
