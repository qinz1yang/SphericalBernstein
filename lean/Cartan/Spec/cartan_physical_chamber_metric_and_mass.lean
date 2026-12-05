import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- The physical chamber density and meridian cometric are uniformly comparable to those of the source. The physical trace, potential, area and unnormalized squared trace satisfy their dimension-specific bounds. -/
def cartan_physical_chamber_metric_and_mass : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → 0 < center.baseStretch → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.physicalBounds k center → Cartan.physicalTable k center → Cartan.physicalMass k center → Cartan.PhysicalChamberForms.ChamberBounds k center

end Cartan.Spec
