import Cartan.Spec.cartan_physical_folded_base_frame
import Cartan.Spec.cartan_folded_base_source_coverage
import Cartan.Spec.cartan_folded_base_smooth_position
import Cartan.Spec.cartan_folded_base_position_injective
import Cartan.Spec.cartan_folded_base_position_embedding
import Cartan.Spec.cartan_folded_base_sampled_unit_normal
import Cartan.Spec.cartan_folded_base_normal_shape_bound

namespace Cartan.Glue

theorem cartan_physical_folded_base_frame :
    Cartan.Spec.cartan_folded_base_source_coverage →
    Cartan.Spec.cartan_folded_base_smooth_position →
    Cartan.Spec.cartan_folded_base_position_injective →
    Cartan.Spec.cartan_folded_base_position_embedding →
    Cartan.Spec.cartan_folded_base_sampled_unit_normal →
    Cartan.Spec.cartan_folded_base_normal_shape_bound →
    Cartan.Spec.cartan_physical_folded_base_frame := by
  intro coverage smoothPosition positionInjective positionEmbedding sampledNormal shapeBound
  intro dim center small bounds
  obtain ⟨base, smooth, points⟩ := smoothPosition dim center small bounds
  have injective := positionInjective coverage dim center small bounds base points
  have embedded := positionEmbedding coverage dim center small bounds base points smooth injective
  obtain ⟨normal, normalEmbedding, normals⟩ :=
    sampledNormal coverage dim center small bounds base points embedded
  exact ⟨base, normal, normalEmbedding, points, normals,
    shapeBound coverage dim center small bounds base normal normalEmbedding points normals⟩

end Cartan.Glue
