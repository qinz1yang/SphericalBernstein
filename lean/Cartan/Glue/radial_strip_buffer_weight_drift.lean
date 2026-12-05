import Cartan.Spec.radial_strip_buffer_weight_drift
import Cartan.Spec.radial_buffer_strip_compact
import Cartan.Spec.radial_buffer_weight_continuous
import Cartan.Spec.radial_buffer_weight_left_bound
import Cartan.Spec.radial_buffer_weight_right_bound
import Cartan.Spec.radial_buffer_drift_bound
import Cartan.Spec.radial_core_window_containment

namespace Cartan.Glue

theorem radial_strip_buffer_weight_drift :
    Cartan.Spec.radial_buffer_strip_compact →
    Cartan.Spec.radial_buffer_weight_continuous →
    Cartan.Spec.radial_buffer_weight_left_bound →
    Cartan.Spec.radial_buffer_weight_right_bound →
    Cartan.Spec.radial_buffer_drift_bound →
    Cartan.Spec.radial_core_window_containment →
    Cartan.Spec.radial_strip_buffer_weight_drift := by
  intro hcompact hcontinuous hleft hright hdrift hbuffer
  intro param hparam
  refine ⟨hcompact param hparam, hcontinuous param hparam, ?_, hbuffer param hparam⟩
  intro time htime
  have hweight : 1 / 2 ^ 18 ≤ Cartan.AngularCylinder.radialWeight param time := by
    by_cases hside : Cartan.AngularCylinder.radialVariable param time ≤ Real.sqrt (3 / 5)
    · exact hleft param hparam time htime hside
    · exact hright param hparam time htime (le_of_not_ge hside)
  exact ⟨hweight, hdrift param hparam time htime⟩

end Cartan.Glue
