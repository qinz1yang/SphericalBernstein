import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Let S be a nonempty compact regular spherical hypersurface with a smooth unit normal. If each point of S has a relatively open neighborhood with normal tube coordinates at a positive radius, there is an outer radius R > 0 such that every r with 0 < r ≤ R gives smooth normal tube coordinates on all of S. -/
def round_normal_tube_compact_gluing : Prop :=
  ∀ (n : ℕ) (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)), Cartan.Round.ClosedSurface n surface → Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → (∀ center ∈ surface, ∃ neighborhood : Set (Cartan.Sphere (n + 1)), IsOpen neighborhood ∧ center ∈ neighborhood ∧ ∃ radius : ℝ, 0 < radius ∧ Cartan.Round.TubeCoordinates (surface ∩ neighborhood) normal radius) → ∃ outer : ℝ, 0 < outer ∧ ∀ radius : ℝ, 0 < radius → radius ≤ outer → Cartan.Round.TubeCoordinates surface normal radius

end Cartan.Spec
