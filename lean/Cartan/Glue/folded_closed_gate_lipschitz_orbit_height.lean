import Cartan.Spec.folded_closed_gate_lipschitz_orbit_height
import Cartan.Spec.folded_closed_jet_radius_box_partials
import Cartan.Spec.folded_log_height_box_lipschitz
import Cartan.Spec.folded_signed_radius_chamber_completion
import Cartan.Spec.folded_unit_orbit_label_reader
import Cartan.Spec.folded_doubled_radius_direction_chart

namespace Cartan.Glue

open AngularCylinder FoldedDoubledRayAtlas

theorem folded_closed_gate_lipschitz_orbit_height :
    Cartan.Spec.folded_closed_jet_radius_box_partials →
    Cartan.Spec.folded_log_height_box_lipschitz →
    Cartan.Spec.folded_signed_radius_chamber_completion →
    Cartan.Spec.folded_unit_orbit_label_reader →
    Cartan.Spec.folded_doubled_radius_direction_chart →
    Cartan.Spec.folded_closed_gate_lipschitz_orbit_height := by
  intro partials rectangle complete reader chart moving dim dimBound param tube rows cap sectionMap buffer
  intro force continuationTime _ surface height solution jet
  have positive : 0 < param := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨profile, profileLip, profileValue⟩ := complete height solution.continuousHeight solution.odd (by
    intro upper upperPos
    obtain ⟨bound, nonneg, estimates⟩ := partials moving param positive tube rows cap buffer height jet upper upperPos
    exact rectangle height solution.smoothHeight upper upperPos bound nonneg estimates)
  obtain ⟨angle, angleLip, angleValue⟩ := reader
  let polar : Point 5 → Point 5 := fun point => (Real.sqrt param * Real.sinh |point.1|, direction point.2)
  obtain ⟨polarLip, polarValue⟩ := chart param positive
  let read : Point 5 → ℝ × ℝ := fun point => (point.1, angle point.2)
  have readLip : LocallyLipschitz read :=
    (LipschitzWith.prod_fst.prodMk (angleLip.comp LipschitzWith.prod_snd)).locallyLipschitz
  refine ⟨fun point => profile (read (polar point)), ⟨?_, ?_⟩, ?_⟩
  · intro point
    simp [polar, reflectTime]
  · intro logq label valid rotation time clock scale scalePos
    have atRay : polar (time, scale • sourceDirection rotation label) =
        (Real.exp logq, sourceDirection rotation label) := polarValue logq label rotation time clock scale scalePos
    change profile (read (polar (time, scale • sourceDirection rotation label))) = height logq label
    rw [atRay]
    change profile (Real.exp logq, angle (sourceDirection rotation label)) = height logq label
    rw [angleValue label valid rotation]
    exact profileValue logq label valid
  · exact locallyLipschitzOn_iff_restrict.mpr ((profileLip.comp readLip).comp polarLip.restrict)

end Cartan.Glue
