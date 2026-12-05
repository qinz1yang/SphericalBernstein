import Cartan.Spec.folded_sharp_level_binding_decay
import Cartan.Spec.folded_binding_closed_gate_height_decay
import Cartan.Spec.folded_binding_flat_cap_extension
import Cartan.Spec.folded_binding_carrier_cap_samples
import Cartan.Spec.binding_divided_scalar_gradient
import Cartan.Spec.folded_binding_distance_vertical_comparison
import Cartan.Spec.angular_binding_projection_tail_estimate

namespace Cartan.Glue

open AngularCylinder FoldedBindingScalarReadout

theorem folded_sharp_level_binding_decay :
    Cartan.Spec.folded_binding_closed_gate_height_decay →
    Cartan.Spec.folded_binding_flat_cap_extension →
    Cartan.Spec.folded_binding_carrier_cap_samples →
    Cartan.Spec.binding_divided_scalar_gradient →
    Cartan.Spec.folded_binding_distance_vertical_comparison →
    Cartan.Spec.angular_binding_projection_tail_estimate →
    Cartan.Spec.folded_sharp_level_binding_decay := by
  intro heightDecay flat samples divided comparison project moving dim large param buffered _
  obtain ⟨cutoff, positive, common⟩ := (heightDecay moving dim large buffered).and
    ((samples moving dim large buffered).and (comparison moving dim large buffered))
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap time inTime map height solution gate graph presentation
  obtain ⟨heightAt, samplesAt, compareAt⟩ := common rows force prepared
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unitAxis : ‖axis‖ = 1 := by simp [axis]
  obtain ⟨field, smooth, zero, flatJet, width, widthPos, agrees⟩ :=
    flat moving dim large rows force time map height solution axis unitAxis
  obtain ⟨sampleStart, sampleOn⟩ := samplesAt height graph presentation axis unitAxis width widthPos
  have equalOnTail (point : Point 6) (member : point ∈ graph.carrier) (beyond : sampleStart < |point.1|) :
      dividedScalar field point = vertical point := by
    obtain ⟨small, hit⟩ := sampleOn point member beyond.le
    rw [← solution.image] at hit
    unfold dividedScalar vertical
    rw [agrees _ small hit]
    change (Cylinder.warp point.1 * point.2 (Fin.last 5)) / Cylinder.warp point.1 = _
    field_simp [(Cylinder.warp_pos point.1).ne']
  intro error errorPos
  obtain ⟨angleStart, angleOn⟩ := compareAt height solution.odd (heightAt time inTime map height solution gate)
    graph presentation (error / 2) (half_pos errorPos)
  obtain ⟨fieldStart, fieldOn⟩ := divided field smooth zero flatJet (error / 2) (half_pos errorPos)
  refine ⟨max (sampleStart + 1) (max angleStart fieldStart), ?_⟩
  intro point member beyond
  have inTail : sampleStart < |point.1| := (lt_add_one _).trans_le ((le_max_left ..).trans beyond)
  have far := (le_max_right ..).trans beyond
  obtain ⟨regular, angleBound⟩ := angleOn point member ((le_max_left ..).trans far)
  obtain ⟨diff, fieldBound⟩ := fieldOn point member.2.1 ((le_max_right ..).trans far)
  have verticalDiff : DifferentiableAt ℝ vertical point :=
    (EuclideanSpace.proj (Fin.last 5) : Vec 6 →L[ℝ] ℝ).differentiableAt.comp point differentiableAt_snd
  have slope := project 6 graph vertical (dividedScalar field) sampleStart equalOnTail point member inTail
    regular verticalDiff diff
  linarith only [slope, angleBound, fieldBound]

end Cartan.Glue
