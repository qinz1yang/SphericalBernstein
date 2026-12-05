import Cartan.Defs
import Cartan.Lib.SignedSphericalVariation

namespace Cartan.Spec

/-- The scalar equator is the only invariant great sphere for axial dimension at least two. A smooth closed stationary hypersurface in the signed class with a strictly negative signed second area derivative supported in the regular band differs from every great sphere. -/
def cartan_signed_variation_excludes_equator : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ surface : Set (Cartan.Sphere (k + 5)), Cartan.Polar.Invariant k surface → (Cartan.greatSphere surface → surface = Cartan.Polar.equator k) ∧ (Cartan.Round.ClosedSurface (k + 4) surface → Cartan.stationary surface → Cartan.exchangesSides surface → Cartan.Polar.NegativeSignedVariation surface → ¬ Cartan.greatSphere surface)

end Cartan.Spec
