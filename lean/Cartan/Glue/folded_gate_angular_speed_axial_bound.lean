import Cartan.Spec.folded_gate_angular_speed_axial_bound
import Cartan.Spec.folded_axial_graph_ray_lipschitz
import Cartan.Spec.folded_axial_meridian_conormal_floor
import Cartan.Spec.round_closed_smooth_field_lipschitz
import Cartan.Spec.folded_axial_normal_pairing_closure
import Cartan.Spec.paired_speed_quotient_lipschitz_on_bounded_set
import Cartan.Spec.folded_axial_radius_lipschitz_jet_bound

namespace Cartan.Glue

open FoldedGateAxialSpeedSamples

theorem folded_gate_angular_speed_axial_bound : Spec.folded_axial_graph_ray_lipschitz →
    Spec.folded_axial_meridian_conormal_floor → Spec.round_closed_smooth_field_lipschitz →
    Spec.folded_axial_normal_pairing_closure → Spec.paired_speed_quotient_lipschitz_on_bounded_set →
    Spec.folded_axial_radius_lipschitz_jet_bound → Spec.folded_gate_angular_speed_axial_bound := by
  intro graphRay meridianFloor fieldLip transfer quotient toJet moving dim large param tube rows cap
    sectionMap buffer force time map height solution gate normal surface speed smoothSpeed _ angular smoothAngular rep
  have positive : 0 < param :=
    div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have unitAxis : ‖axis‖ = 1 := by simp [axis, Round.axis]
  let samples := rayJet sectionMap height axis
  obtain ⟨member, sampleLip, sampleEstimate⟩ :=
    graphRay moving dim large tube rows cap buffer force time map height solution gate axis unitAxis
  obtain ⟨lower, lowerPos, meridianEstimate⟩ :=
    meridianFloor moving param positive tube rows cap buffer height solution.smoothHeight gate
  obtain ⟨normalLip, normalEstimate⟩ := fieldLip (dim + 4) (Set.range map) surface.closed _ normal surface.unit.1
  obtain ⟨speedLip, speedEstimate⟩ := fieldLip (dim + 4) (Set.range map) surface.closed _ speed smoothSpeed
  have pairing := transfer moving dim large tube rows cap buffer force time map height solution gate axis unitAxis
    member sampleEstimate.continuousOn normal surface normalEstimate.continuousOn lower meridianEstimate
  let values := fun site : ℝ × ℝ => angular (Real.log site.1) site.2
  obtain ⟨constant, estimate⟩ := quotient (dim + 6) radiusBox radiusBox_bounded (Round.inSpace (Set.range map))
    samples normal speed values member sampleLip normalLip speedLip sampleEstimate normalEstimate speedEstimate
    lower lowerPos pairing (fun site inside => rep (Real.log site.1) site.2 inside.2 axis unitAxis)
  exact toJet moving param positive tube rows cap buffer angular smoothAngular constant estimate

end Cartan.Glue
