import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- Every ambient twice continuously differentiable test admits a signed test with the same full first variation at every signed graph in the open tube. -/
def short_graph_variation_signed_projection : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ test : Cartan.PhysicalDistanceHomotopy.Height k, ContDiff ℝ 2 test → ∃ projected : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center projected ∧ ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → Cartan.PhysicalSchauderVariation.fullFirstArea k center normal height test = Cartan.PhysicalSchauderVariation.fullFirstArea k center normal height projected

end Cartan.Spec
