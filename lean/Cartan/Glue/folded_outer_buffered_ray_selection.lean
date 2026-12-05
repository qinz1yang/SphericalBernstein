import Cartan.Spec.folded_outer_buffered_ray_selection
import Cartan.Spec.folded_outer_height_extends_to_axial_face
import Cartan.Spec.folded_outer_nearby_ray_root
import Cartan.Spec.folded_outer_remote_ray_exclusion

namespace Cartan.Glue

open FoldedOuterMeridian

theorem folded_outer_buffered_ray_selection :
    Cartan.Spec.folded_outer_height_extends_to_axial_face →
    Cartan.Spec.folded_outer_nearby_ray_root →
    Cartan.Spec.folded_outer_remote_ray_exclusion →
    Cartan.Spec.folded_outer_buffered_ray_selection := by
  classical
  intro extendHeight nearby exclude moving dim dimBound param tube rows cap sectionMap buffer base height normal
    presentation hypersurface cut cutPos transverse tolerance tolerancePos
  obtain ⟨extended, continuous, finite⟩ :=
    extendHeight moving dim dimBound tube rows cap buffer base height presentation
  obtain ⟨width, widthPos, widthLe, nearRadius, nearPos, nearEstimate⟩ :=
    nearby moving dim dimBound tube rows cap buffer base height extended normal presentation
      continuous finite hypersurface cut cutPos transverse tolerance tolerancePos
  obtain ⟨farRadius, farPos, farEstimate⟩ :=
    exclude moving dim dimBound tube rows cap buffer base height extended normal presentation
      continuous finite hypersurface cut cutPos width widthPos
  refine ⟨min nearRadius farRadius, lt_min nearPos farPos, ?_⟩
  intro offset smooth small image symmetric
  have roots := nearEstimate offset smooth (small.mono (by decide) (min_le_left _ _)) symmetric
  have close := farEstimate offset (small.mono (by decide) (min_le_right _ _))
  let angle : Cartan.Field ℝ := fun logq label =>
    if site : logq ∈ logZone dim cut ∧ label ∈ SharpContinuation.labels then
      (roots logq site.1 label site.2).exists.choose
    else 0
  have chosen (logq : ℝ) (inZone : logq ∈ logZone dim cut) (label : ℝ)
      (inLabels : label ∈ SharpContinuation.labels) :
      |angle logq label| ≤ 1 / 2 ^ 18 ∧ |angle logq label - height logq label| ≤ width ∧
        (rayOrbit dim (Folded.roundSection moving rows) logq label (angle logq label) ∩
          Round.graph base normal offset).Nonempty := by
    have site : logq ∈ logZone dim cut ∧ label ∈ SharpContinuation.labels := ⟨inZone, inLabels⟩
    simpa only [angle, dite_eq_left site] using
      (roots logq inZone label inLabels).exists.choose_spec
  refine ⟨angle, ?_, ?_⟩
  · intro logq inZone label inLabels
    have root := chosen logq inZone label inLabels
    refine ⟨root.1, fun amount buffered => ⟨?_, ?_⟩⟩
    · intro hit
      exact (roots logq inZone label inLabels).unique
        ⟨buffered, close logq inZone label inLabels amount buffered hit, hit⟩ root
    · rintro rfl
      exact root.2.2
  · intro logq inZone label inLabels
    exact (chosen logq inZone label inLabels).2.1.trans widthLe

end Cartan.Glue
