import Cartan.Spec.cylinder_band_coordinate_geometry
import Cartan.Spec.cylinder_band_unique_coordinates
import Cartan.Spec.cylinder_band_affine_derivative
import Cartan.Spec.cylinder_band_differential_norm
import Cartan.Spec.cylinder_band_fixed_fiber_gram
import Cartan.Spec.cylinder_band_density_from_gram

namespace Cartan.Glue

theorem cylinder_band_coordinate_geometry :
    Cartan.Spec.cylinder_band_unique_coordinates →
    Cartan.Spec.cylinder_band_affine_derivative →
    Cartan.Spec.cylinder_band_differential_norm →
    Cartan.Spec.cylinder_band_fixed_fiber_gram →
    Cartan.Spec.cylinder_band_density_from_gram →
    Cartan.Spec.cylinder_band_coordinate_geometry := by
  intro coordinates affine normLaw gram density dim hdim
  refine ⟨coordinates dim hdim, normLaw affine dim hdim, ?_⟩
  intro chart base direction smooth time_pos direction_unit angle_unit tangent
  exact density dim hdim _ _ _ time_pos
    (gram affine dim chart base direction smooth time_pos direction_unit angle_unit tangent)

end Cartan.Glue
