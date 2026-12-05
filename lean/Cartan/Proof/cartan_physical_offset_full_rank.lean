import Cartan.Spec.cartan_physical_offset_full_rank
import Cartan.Lib.PhysicalOffsetGlobalShape
import Cartan.Lib.PhysicalOffsetRayDifferential

namespace Cartan.Proof

theorem cartan_physical_offset_full_rank : Cartan.Spec.cartan_physical_offset_full_rank := by
  intro dim center parametrize normal dimension bounds frame
  haveI : NeZero dim := ⟨by rcases dimension with rfl | rfl <;> decide⟩
  exact PhysicalOffsetRayDifferential.fullRank_of_shapeBound frame.toNormalEmbedding
    (PhysicalOffsetGlobalShape.shape_bound frame dimension bounds)

end Cartan.Proof
