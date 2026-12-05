import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PhysicalDistanceJetFields

namespace Cartan.Spec

/-- First-jet convergence to a C² height preserves the symmetry laws, the closed height bound on the center, and the squared distance-gradient bound on the open chamber. -/
def cartan_physical_distance_gate_jet_limit : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (heights : ℕ → Cartan.PhysicalDistanceHomotopy.Height k) (height : Cartan.PhysicalDistanceHomotopy.Height k) (signed : ∀ index, Cartan.PhysicalDistanceHomotopy.SignedC2 k center (heights index)) (regular : ContDiff ℝ 2 height), (∀ index, Cartan.PhysicalDistanceHomotopy.Gate k center (heights index) (1 / 2000)) → Filter.Tendsto (fun index => Cartan.PhysicalDistanceJetFields.ofHeight (heights index) (signed index).regular) Filter.atTop (nhds (Cartan.PhysicalDistanceJetFields.ofHeight height regular)) → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height ∧ Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000)

end Cartan.Spec
