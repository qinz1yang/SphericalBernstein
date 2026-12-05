import Cartan.Defs
import Cartan.Lib.PhysicalCharacterTestJets
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- At each twice continuously differentiable graph in the open tube, normalized Hausdorff first variation is given by a continuous linear functional of the test value and its ambient differential on the sphere. -/
def short_graph_first_area_jet_functional : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.PhysicalSignedTube.SignedTube dim center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height dim, ContDiff ℝ 2 height → Cartan.PhysicalSchauderVariation.inTube dim center height → ∃ functional : Cartan.PhysicalCharacterTestJets.JetField dim →L[ℝ] ℝ, ∀ (test : Cartan.PhysicalDistanceHomotopy.Height dim) (regular : ContDiff ℝ 2 test), Cartan.PhysicalSchauderVariation.fullFirstArea dim center normal height test = functional (Cartan.PhysicalCharacterTestJets.sphereJet test regular)

end Cartan.Spec
