import Cartan.Defs
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- The certified trial Gram matrices give negative two-planes for the two upper comparison forms. The planes can be realized by smooth functions supported in the open physical chamber. -/
def cartan_physical_trial_index_planes : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → 0 < center.baseStretch → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.physicalTrials k center → Cartan.PhysicalChamberForms.LowerCounts k center

end Cartan.Spec
