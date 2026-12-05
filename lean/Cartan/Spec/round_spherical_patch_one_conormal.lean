import Cartan.Defs
import Cartan.Lib.CylinderLiftSlicePatches

namespace Cartan.Spec

/-- For a regular hypersurface patch in a unit sphere, vanishing of mean in every spherical unit normal is equivalent to vanishing in any one nonzero spherical conormal. -/
def round_spherical_patch_one_conormal : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Round.Space (dim + 2))), (∀ point ∈ surface, ‖point‖ = 1) → ∀ (point : Cartan.Round.Space (dim + 2)) (patch : Cartan.Round.Patch dim (dim + 2)), Cartan.Round.Patch.At patch surface point → ∀ (vector : Cartan.Round.Space (dim + 2)), vector ≠ 0 → inner ℝ point vector = 0 → Cartan.Round.Patch.PerpColumns patch vector → ((∀ normal, Cartan.Round.NormalAt patch normal → Cartan.Round.mean patch.chart patch.base normal = 0) ↔ Cartan.Round.mean patch.chart patch.base vector = 0)

end Cartan.Spec
