import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- If all patch means vanish for all unit spherical normals on a dense subset of a spherical hypersurface, they vanish in every patch at every point. -/
def round_minimal_of_dense_patch_tests : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))) (samples : Set (Cartan.Round.Space (dim + 2))), samples ⊆ Cartan.Round.inSpace surface → Cartan.Round.inSpace surface ⊆ closure samples → (∀ point ∈ samples, ∀ patch : Cartan.Round.Patch dim (dim + 2), patch.At (Cartan.Round.inSpace surface) point → ∀ normal, Cartan.Round.NormalAt patch normal → Cartan.Round.mean patch.chart patch.base normal = 0) → Cartan.Round.Minimal dim (Cartan.Round.inSpace surface)

end Cartan.Spec
