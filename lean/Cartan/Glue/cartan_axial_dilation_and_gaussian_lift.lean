import Cartan.Spec.cartan_axial_dilation_and_gaussian_lift
import Cartan.Spec.axial_reflected_force_face_limit
import Cartan.Spec.axial_affine_gaussian_force_criterion
import Cartan.Spec.axial_rotated_link_regularity
import Cartan.Spec.axial_rotated_link_normal_trace
import Cartan.Spec.axial_rotated_link_area_element
import Cartan.Spec.axial_compact_lift_stationarity_from_trace

namespace Cartan.Glue

theorem cartan_axial_dilation_and_gaussian_lift :
    Cartan.Spec.axial_reflected_force_face_limit →
    Cartan.Spec.axial_affine_gaussian_force_criterion →
    Cartan.Spec.axial_rotated_link_regularity →
    Cartan.Spec.axial_rotated_link_normal_trace →
    Cartan.Spec.axial_rotated_link_area_element →
    Cartan.Spec.axial_compact_lift_stationarity_from_trace →
    Cartan.Spec.cartan_axial_dilation_and_gaussian_lift := by
  intro face gaussian regular trace density compact criterion radial surface normal reflected
  refine ⟨face surface normal reflected, gaussian surface normal reflected.1 reflected.2.1, ?_⟩
  intro dim admissible
  have regularLift := regular dim admissible (radial dim (Nat.le_trans (by decide : 1 ≤ 4) admissible))
    surface normal reflected
  have traceLift := trace dim admissible surface normal reflected
  refine ⟨⟨regularLift, ?_⟩, compact criterion dim admissible surface normal reflected regularLift traceLift⟩
  intro point positive direction unitDirection patch atPoint
  exact ⟨fun target atTarget => (traceLift point positive direction unitDirection patch atPoint target atTarget).2,
    density dim admissible surface point positive.2 patch atPoint (normal point)
      (reflected.2.1.2 point patch atPoint) direction unitDirection⟩

end Cartan.Glue
