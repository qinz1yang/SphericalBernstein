import Cartan.Spec.folded_lift_binding_differential
import Cartan.Spec.folded_binding_first_span_row_factors
import Cartan.Spec.folded_binding_matrix_angle_jet
import Cartan.Spec.folded_binding_turned_ray_disk_jet
import Cartan.Spec.folded_binding_oriented_normal_disk
import Cartan.Spec.folded_binding_normal_graph_jet
import Cartan.Spec.folded_binding_dilated_disk_immersion

namespace Cartan.Glue

theorem folded_lift_binding_differential :
    Cartan.Spec.folded_binding_first_span_row_factors →
    Cartan.Spec.folded_binding_matrix_angle_jet →
    Cartan.Spec.folded_binding_turned_ray_disk_jet →
    Cartan.Spec.folded_binding_oriented_normal_disk →
    Cartan.Spec.folded_binding_normal_graph_jet →
    Cartan.Spec.folded_binding_dilated_disk_immersion →
    Cartan.Spec.folded_lift_binding_differential := by
  intro rowFactors angleJet rayJet normalGerm graphJet diskImmersion
  intro data dim param positive _buffer rows caps lift liftGraph point binding
  obtain ⟨angle, smoothAngle, zeroAngle, flatAngle, angleSamples⟩ :=
    angleJet data rows (rowFactors data param rows caps)
  obtain ⟨ray, rayFirstJet, raySamples⟩ := rayJet data.base
  obtain ⟨normal, smoothNormal, normalSamples⟩ := normalGerm data.base ray rayFirstJet raySamples
  obtain ⟨centerJet, centerSamples⟩ := graphJet _ _ _ ray normal angle rayFirstJet raySamples
    smoothNormal normalSamples smoothAngle zeroAngle flatAngle angleSamples
  exact diskImmersion dim param positive (Folded.roundSection data rows) _ centerJet centerSamples
    lift liftGraph point binding

end Cartan.Glue
