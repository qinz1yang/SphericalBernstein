import Cartan.Spec.foundations_geometry
import Cartan.Spec.round_hypersurface_stationarity_and_jacobi
import Cartan.Spec.round_normal_graph_tube_and_operator
import Cartan.Spec.cartan_polar_section_and_reflection
import Cartan.Spec.cartan_axial_dilation_and_gaussian_lift
import Cartan.Spec.cartan_cylinder_level_equation
import Cartan.Spec.cartan_angular_forcing_weight
import Cartan.Spec.cartan_moving_angular_area_hessian
import Cartan.Spec.cartan_signed_variation_excludes_equator

namespace Cartan.Glue

theorem foundations_geometry : Cartan.Spec.round_hypersurface_stationarity_and_jacobi →
    Cartan.Spec.round_normal_graph_tube_and_operator → Cartan.Spec.cartan_polar_section_and_reflection →
    Cartan.Spec.cartan_axial_dilation_and_gaussian_lift → Cartan.Spec.cartan_cylinder_level_equation →
    Cartan.Spec.cartan_angular_forcing_weight → Cartan.Spec.cartan_moving_angular_area_hessian →
    Cartan.Spec.cartan_signed_variation_excludes_equator → Cartan.Spec.foundations_geometry :=
  fun _ _ _ _ _ _ _ _ => True.intro

end Cartan.Glue
