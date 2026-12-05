import Cartan.Spec.smooth_sheet_limit_ambient_offsets
import Cartan.Spec.embedded_sphere_round_unit_normal
import Cartan.Spec.embedded_sphere_round_tube_coordinates
import Cartan.Spec.smooth_sheet_limit_local_round_heights
import Cartan.Spec.smooth_sheet_limit_glue_ambient_heights

namespace Cartan.Glue

theorem smooth_sheet_limit_ambient_offsets :
    Cartan.Spec.embedded_sphere_round_unit_normal →
    Cartan.Spec.embedded_sphere_round_tube_coordinates →
    Cartan.Spec.smooth_sheet_limit_local_round_heights →
    Cartan.Spec.smooth_sheet_limit_glue_ambient_heights →
    Cartan.Spec.smooth_sheet_limit_ambient_offsets := by
  intro unitNormal tubeCoordinates localHeights globalHeights dim surfaces limit sphereImage sheetLimit
  obtain ⟨normal, normal_ok⟩ := unitNormal dim limit sphereImage
  obtain ⟨tube⟩ := tubeCoordinates dim limit normal sphereImage normal_ok
  exact globalHeights dim surfaces limit normal sheetLimit normal_ok tube
    (localHeights dim surfaces limit normal sheetLimit tube)

end Cartan.Glue
