import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- In a patch of a hypersurface of a unit sphere, zero mean for one unit spherical normal gives zero mean for every unit spherical normal at its base. -/
def round_patch_zero_mean_all_normals : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))) (point : Cartan.Round.Space (dim + 2)) (patch : Cartan.Round.Patch dim (dim + 2)), patch.At (Cartan.Round.inSpace surface) point → ∀ unitNormal, Cartan.Round.NormalAt patch unitNormal → Cartan.Round.mean patch.chart patch.base unitNormal = 0 → ∀ other, Cartan.Round.NormalAt patch other → Cartan.Round.mean patch.chart patch.base other = 0

end Cartan.Spec
