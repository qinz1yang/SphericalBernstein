import Cartan.Defs
import Cartan.Lib.PhysicalCharacterTestJets
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- At a signed base height, the full first area variation of a test twisted by one rotation and optional reflection equals the full first area variation of the original test. -/
def short_graph_first_area_single_motion : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.PhysicalSignedTube.SignedTube dim center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height dim, Cartan.PhysicalDistanceHomotopy.SignedC2 dim center height → ∀ (test : Cartan.PhysicalDistanceHomotopy.Height dim) (motion : Cartan.PhysicalCharacterTestJets.Motion dim), Cartan.PhysicalSchauderVariation.fullFirstArea dim center normal height (Cartan.PhysicalCharacterTestJets.twist motion test) = Cartan.PhysicalSchauderVariation.fullFirstArea dim center normal height test

end Cartan.Spec
