import Cartan.Spec.cartan_folded_binding_cutoff_error
import Cartan.Spec.cartan_folded_binding_disk_trace_extension
import Cartan.Spec.cartan_folded_binding_polar_meridian
import Cartan.Spec.cartan_binding_polar_curvature_extension
import Cartan.Spec.cartan_binding_meridian_inverse_metric
import Cartan.Spec.cartan_binding_volume_error_polar_jet
import Cartan.Spec.cartan_binding_transition_density_bounds

namespace Cartan.Glue

theorem cartan_folded_binding_cutoff_error :
    Cartan.Spec.cartan_folded_binding_disk_trace_extension →
    Cartan.Spec.cartan_folded_binding_polar_meridian →
    Cartan.Spec.cartan_binding_polar_curvature_extension →
    Cartan.Spec.cartan_binding_meridian_inverse_metric →
    Cartan.Spec.cartan_binding_volume_error_polar_jet →
    Cartan.Spec.cartan_binding_transition_density_bounds →
    Cartan.Spec.cartan_folded_binding_cutoff_error := by
  intro diskTrace polarMeridian polarCurvature metricBound polarJet transition
  intro data dim dimBound param buffered rows capRows sectionMap sectionBuffer tolerance tolerancePos
  have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
  have paramPos : 0 < param := div_pos (by norm_num) (by linarith)
  obtain ⟨core, signed, traceAgreement⟩ := diskTrace data dim param dimBound paramPos rows capRows
  obtain ⟨polar⟩ := polarMeridian data param paramPos buffered rows capRows sectionBuffer
  have curvature := polarCurvature param sectionMap paramPos polar
  have metric := metricBound param sectionMap paramPos sectionBuffer polar
  have jets := polarJet dim param sectionMap paramPos polar curvature core signed.1 traceAgreement
  obtain ⟨scale, positive, bounds⟩ := transition dim param sectionMap _ paramPos metric jets tolerance tolerancePos
  exact ⟨scale, positive, core, signed, bounds⟩

end Cartan.Glue
