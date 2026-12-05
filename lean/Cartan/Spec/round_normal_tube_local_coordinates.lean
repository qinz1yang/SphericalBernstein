import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Let S be a regular spherical hypersurface of positive dimension with a smooth unit normal N along S. Every point of S lies in an open set U of the sphere for which the intersection of S with U has smooth tube coordinates for N at some positive radius. -/
def round_normal_tube_local_coordinates : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)), Cartan.Round.Regular n (Cartan.Round.inSpace surface) → Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → ∀ center ∈ surface, ∃ neighborhood : Set (Cartan.Sphere (n + 1)), IsOpen neighborhood ∧ center ∈ neighborhood ∧ ∃ radius : ℝ, 0 < radius ∧ Cartan.Round.TubeCoordinates (surface ∩ neighborhood) normal radius

end Cartan.Spec
