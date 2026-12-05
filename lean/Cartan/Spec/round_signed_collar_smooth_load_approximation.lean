import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- Assume the surface is invariant under the rotation and axial orthogonal action and is also preserved by the reflection sigma. Every signed order-zero collar load is a pointwise trace limit of smooth signed collar loads with uniformly bounded order-zero Hölder norms. -/
def round_signed_collar_smooth_load_approximation : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.invariant surface → Set.image Cartan.sigma surface = surface → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (load : collar.sections 0), ∃ (loads : ℕ → collar.sections 0) (bound : ℝ), (∀ index, ContDiff ℝ Cartan.Round.smoothOrder (collar.rep (loads index))) ∧ (∀ index, ‖loads index‖ ≤ bound) ∧ ∀ point ∈ Cartan.Round.inSpace surface, Filter.Tendsto (fun index => collar.rep (loads index) point) Filter.atTop (nhds (collar.rep load point))

end Cartan.Spec
