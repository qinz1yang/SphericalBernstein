import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PhysicalDistanceJetFields

namespace Cartan.Spec

/-- For each signed test, the directional derivative of chamber graph area at every signed gated height is given by a single continuous functional of the ambient first jet in the compact-open topology. -/
def cartan_physical_distance_gated_area_functional : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (test : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center test → ∃ variation : Cartan.PhysicalDistanceJetFields.JetField (k + 6) → ℝ, Continuous variation ∧ ∀ (height : Cartan.PhysicalDistanceHomotopy.Height k) (signed : Cartan.PhysicalDistanceHomotopy.SignedC2 k center height), Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → HasDerivAt (fun step : ℝ => Cartan.PhysicalDistanceHomotopy.graphArea k center (height + step • test)) (variation (Cartan.PhysicalDistanceJetFields.ofHeight height signed.regular)) 0

end Cartan.Spec
