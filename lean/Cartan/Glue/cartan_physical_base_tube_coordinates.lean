import Cartan.Spec.cartan_physical_base_tube_coordinates
import Cartan.Spec.physical_base_section_order
import Cartan.Spec.physical_base_normal_orbit_bounds
import Cartan.Spec.physical_base_support_all_orbits
import Cartan.Spec.round_bilateral_support_ray_injective
import Cartan.Spec.round_bounded_shape_ray_rank
import Cartan.Spec.round_tube_coordinates_of_ray_rank_injective

namespace Cartan.Glue

theorem cartan_physical_base_tube_coordinates :
    Cartan.Spec.physical_base_section_order →
    Cartan.Spec.physical_base_normal_orbit_bounds →
    Cartan.Spec.physical_base_support_all_orbits →
    Cartan.Spec.round_bilateral_support_ray_injective →
    Cartan.Spec.round_bounded_shape_ray_rank →
    Cartan.Spec.round_tube_coordinates_of_ray_rank_injective →
    Cartan.Spec.cartan_physical_base_tube_coordinates := by
  intro order orbitBounds transfer injectivity rank coordinates dim center base normal small bounds frame support
  have two_le : 2 ≤ dim := by omega
  have chords := transfer dim center base normal (by omega) frame support
    (order dim center bounds) (orbitBounds dim center base normal two_le frame)
  exact coordinates dim base normal (Real.arctan (1 / 49)) (Real.arctan_pos.mpr (by norm_num))
    frame.toNormalEmbedding (injectivity dim base normal frame.embedded.isEmbedding.injective frame.unit chords)
    (rank dim base normal frame.toNormalEmbedding frame.curvature)

end Cartan.Glue
