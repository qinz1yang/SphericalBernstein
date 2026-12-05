import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- For a regular meridian with zero physical trace, every round patch of a hypersurface containing its principal orbits and their reflections has zero mean at those samples in either unit spherical normal. -/
def folded_signed_principal_orbit_trace : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ (physical : Cartan.Field (Cartan.Vec 4)) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.FoldedEndpointOrbits.RegularMeridian physical → Cartan.FoldedEndpointOrbits.signedSamples dim physical ⊆ surface → (∀ beta label, Cartan.interior beta label → (Cartan.physicalGeometry dim physical beta label).trace = 0) → ∀ point ∈ Cartan.Round.inSpace (Cartan.FoldedEndpointOrbits.signedSamples dim physical), ∀ patch : Cartan.Round.Patch (dim + 4) (dim + 6), patch.At (Cartan.Round.inSpace surface) point → ∀ normal, Cartan.Round.NormalAt patch normal → Cartan.Round.mean patch.chart patch.base normal = 0

end Cartan.Spec
