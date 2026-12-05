import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- A compact regular spherical hypersurface admits a smooth Euclidean tubular foot on a neighborhood of a compactly supported cutoff. The foot fixes the surface and the cutoff equals one there. -/
def round_closed_surface_cutoff_retraction : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.Round.ClosedSurface (dim + 4) surface → Nonempty (Cartan.SignedNormalHolderChart.Collar dim surface)

end Cartan.Spec
