import Cartan.Spec.folded_lift_buffered_angular_rank
import Cartan.Spec.folded_round_section_offbinding_unit_c1
import Cartan.Spec.buffered_meridian_signed_axial_slope
import Cartan.Spec.buffered_meridian_physical_chord
import Cartan.Spec.buffered_physical_orbit_scales
import Cartan.Spec.meridian_orbit_lift_chord_control
import Cartan.Spec.sphere_rank_of_centered_chord

namespace Cartan.Glue

theorem folded_lift_buffered_angular_rank :
    Cartan.Spec.folded_round_section_offbinding_unit_c1 →
    Cartan.Spec.buffered_meridian_signed_axial_slope →
    Cartan.Spec.buffered_meridian_physical_chord →
    Cartan.Spec.buffered_physical_orbit_scales →
    Cartan.Spec.meridian_orbit_lift_chord_control →
    Cartan.Spec.sphere_rank_of_centered_chord →
    Cartan.Spec.folded_lift_buffered_angular_rank := by
  intro regular slope meridian scales orbit rank data dim param positive tube rows smoothRows
  let sectionMap := Cartan.Folded.roundSection data rows
  change Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → _
  intro buffer lift graph point nonzero smooth
  have sectionData := regular data param tube rows smoothRows
  have unitSection : ∀ site ∈ Cartan.FoldedLiftChords.chamber, ‖sectionMap site.1 site.2‖ = 1 :=
    fun site mem => (sectionData site mem).1
  apply rank (dim + 4) (dim + 5) lift point _ smooth
  apply orbit dim (Cartan.Folded.dilatedSection param sectionMap) _ _ lift graph point nonzero
  · intro site mem
    have differentiable := (sectionData site mem).2
    exact meridian sectionMap param positive buffer unitSection site mem differentiable
      (slope sectionMap buffer.radial site mem differentiable)
  · exact fun site mem => scales sectionMap param positive buffer site mem (unitSection site mem)

end Cartan.Glue
