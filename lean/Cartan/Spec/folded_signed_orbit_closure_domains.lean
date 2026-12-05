import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- If an embedded sphere is the closure of the signed principal orbits and contains the fixed axial sphere, it is invariant under the full rotation group and reflection exchanges its two complementary domains. -/
def folded_signed_orbit_closure_domains : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ (physical : Cartan.Field (Cartan.Vec 4)) (map : Cartan.SharpContinuation.SphereMap dim), Cartan.Round.Embedding (dim := dim + 4) map → Set.range map = closure (Cartan.FoldedEndpointOrbits.signedSamples dim physical) → {point : Cartan.Sphere (dim + 5) | Cartan.sigma point = point} ⊆ Set.range map → Cartan.invariant (Set.range map) ∧ Cartan.exchangesSides (Set.range map)

end Cartan.Spec
