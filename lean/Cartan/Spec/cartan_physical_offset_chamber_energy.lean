import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- Assume `CenterFrame`. At every rotated positive interior sample, the squared norm of the normal differential is at most `V - (dim + 4)` times the squared norm of the position differential, where `V` is the sampled potential. -/
def cartan_physical_offset_chamber_energy : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization dim) (normal : Cartan.PhysicalTubeTransfer.AmbientField dim), Cartan.PhysicalTubeTransfer.CenterFrame dim center parametrize normal → Cartan.PhysicalOffsetRankData.ChamberEnergyBound center parametrize normal

end Cartan.Spec
