import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Let S be a nonempty compact regular spherical hypersurface with a smooth unit normal N and given smooth normal tube coordinates of radius R > 0. There is one bound r with 0 < r ≤ R such that every height h smooth along S with |h(p)| < r for all p in S admits a diffeomorphism of the sphere taking each p in S to its normal graph point at height h(p) and taking S onto that graph. -/
def round_normal_tube_ambient_height_extension : Prop :=
  ∀ (n : ℕ) (surface : Set (Cartan.Sphere (n + 1))) (normal : Cartan.Round.Space (n + 2) → Cartan.Round.Space (n + 2)) (outer : ℝ), Cartan.Round.ClosedSurface n surface → Cartan.Round.UnitNormal n (Cartan.Round.inSpace surface) normal → 0 < outer → Cartan.Round.TubeCoordinates surface normal outer → ∃ radius : ℝ, 0 < radius ∧ radius ≤ outer ∧ Cartan.Round.AmbientGraph surface normal radius

end Cartan.Spec
