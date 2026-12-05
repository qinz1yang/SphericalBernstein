import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- The improved first-jet gate gives a whole Hölder neighborhood of height increments in the original closed gate. -/
def physical_distance_gate_first_jet_neighborhood : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → ∀ strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2, Filter.Eventually (fun change : strong.Carrier => Cartan.PhysicalDistanceHomotopy.Gate k center (height + strong.rep change) (1 / 2000)) (nhds 0)

end Cartan.Spec
