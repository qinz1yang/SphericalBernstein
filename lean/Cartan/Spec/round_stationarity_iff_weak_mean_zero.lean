import Cartan.Defs
import Cartan.Lib.RoundHausdorffVariation
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- Assuming the chart area formula, stationarity under the full class of smooth ambient diffeomorphism families is equivalent to vanishing of the integral pairing of the spherical mean curvature vector with every smooth Euclidean vector field. -/
def round_stationarity_iff_weak_mean_zero : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → (Cartan.stationary surface ↔ Cartan.Round.WeakMeanZero surface)

end Cartan.Spec
