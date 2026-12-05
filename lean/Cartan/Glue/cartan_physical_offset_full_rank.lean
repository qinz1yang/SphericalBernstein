import Cartan.Spec.cartan_physical_offset_full_rank
import Cartan.Spec.cartan_physical_offset_positive_source_cover
import Cartan.Spec.cartan_physical_offset_source_reflection
import Cartan.Spec.cartan_physical_offset_chamber_energy
import Cartan.Spec.cartan_physical_offset_global_shape_bound
import Cartan.Spec.cartan_round_offset_ray_differential
import Cartan.Spec.cartan_round_offset_full_rank_of_shape_bound

namespace Cartan.Glue

theorem cartan_physical_offset_full_rank :
    Cartan.Spec.cartan_physical_offset_positive_source_cover →
    Cartan.Spec.cartan_physical_offset_source_reflection →
    Cartan.Spec.cartan_physical_offset_chamber_energy →
    Cartan.Spec.cartan_physical_offset_global_shape_bound →
    Cartan.Spec.cartan_round_offset_ray_differential →
    Cartan.Spec.cartan_round_offset_full_rank_of_shape_bound →
    Cartan.Spec.cartan_physical_offset_full_rank := by
  intro cover reflect chamber bound differentiate rank dim center parametrize normal small bounds frame
  have positive : 0 < dim := by rcases small with rfl | rfl <;> decide
  have sourceCover := cover dim positive
  exact rank dim parametrize normal
    (bound dim center parametrize normal small bounds frame sourceCover
      (reflect dim center parametrize sourceCover frame.pointSamples)
      (chamber dim center parametrize normal frame))
    (differentiate dim parametrize normal frame.toNormalEmbedding)

end Cartan.Glue
