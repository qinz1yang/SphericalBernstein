import Cartan.Spec.cartan_polar_section_and_reflection
import Cartan.Spec.cartan_even_radial_extension
import Cartan.Spec.cartan_chamber_representative
import Cartan.Spec.cartan_chamber_signed_reflection
import Cartan.Spec.cartan_smooth_invariant_restriction
import Cartan.Spec.cartan_smooth_wall_even_extension
import Cartan.Spec.cartan_coorientation_side_exchange

namespace Cartan.Glue

theorem cartan_polar_section_and_reflection :
    Cartan.Spec.cartan_even_radial_extension →
    Cartan.Spec.cartan_chamber_representative →
    Cartan.Spec.cartan_chamber_signed_reflection →
    Cartan.Spec.cartan_smooth_invariant_restriction →
    Cartan.Spec.cartan_smooth_wall_even_extension →
    Cartan.Spec.cartan_coorientation_side_exchange →
    Cartan.Spec.cartan_polar_section_and_reflection := by
  intro radial representative reflection restriction extend exchange dim dim_pos
  refine ⟨radial dim dim_pos, representative dim dim_pos, reflection dim dim_pos, ?_,
    exchange dim dim_pos⟩
  intro restricted
  exact ⟨restriction dim dim_pos restricted, extend dim dim_pos restricted⟩

end Cartan.Glue
