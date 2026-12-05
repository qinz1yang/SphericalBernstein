import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- A field smooth along a closed regular round hypersurface is Lipschitz on its Euclidean image for ambient chord distance. -/
def round_closed_smooth_field_lipschitz : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))), Cartan.Round.ClosedSurface dim surface → ∀ (Target : Type) [NormedAddCommGroup Target] [NormedSpace ℝ Target] (field : Cartan.Vec (dim + 2) → Target), Cartan.Round.SmoothAlong dim (Cartan.Round.inSpace surface) field → ∃ constant : NNReal, LipschitzOnWith constant field (Cartan.Round.inSpace surface)

end Cartan.Spec
