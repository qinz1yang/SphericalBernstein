import Cartan.Spec.cartan_folded_orbit_signed_sides
import Cartan.Spec.cartan_folded_dilated_label_parity
import Cartan.Spec.cartan_folded_orbit_image_of_label_parity
import Cartan.Spec.cartan_folded_orbit_image_contains_fixed_locus
import Cartan.Spec.cartan_embedded_sphere_image_unit_normal
import Cartan.Spec.cartan_axial_fixed_locus_normal_witness
import Cartan.Spec.cartan_connected_reflection_normal_sign
import Cartan.Proof.cartan_coorientation_side_exchange

namespace Cartan.Glue

theorem cartan_folded_orbit_signed_sides :
    Cartan.Spec.cartan_folded_dilated_label_parity →
    Cartan.Spec.cartan_folded_orbit_image_of_label_parity →
    Cartan.Spec.cartan_folded_orbit_image_contains_fixed_locus →
    Cartan.Spec.cartan_embedded_sphere_image_unit_normal →
    Cartan.Spec.cartan_axial_fixed_locus_normal_witness →
    Cartan.Spec.cartan_connected_reflection_normal_sign →
    Cartan.Spec.cartan_folded_orbit_signed_sides := by
  intro labelParity orbitSymmetry binding coorientation fixedNormal propagate
  intro data dim dimBound rows
  let param := 3 / ((dim : ℝ) - 1)
  let physical := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows)
  let surface := Cartan.Folded.orbitImage dim physical
  change Cartan.FoldedCenterPreparation.SphereImage dim surface →
    Cartan.invariant surface ∧ Cartan.exchangesSides surface
  intro embedded
  have positive : 0 < param := by
    have lower : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimBound
    exact div_pos (by norm_num) (by linarith)
  have hasAxis : 1 ≤ dim := by omega
  obtain ⟨invariant, preserved⟩ := orbitSymmetry dim physical (labelParity data rows param)
  obtain ⟨closedSurface, connected, normal, unitNormal⟩ := coorientation dim surface embedded
  obtain ⟨point, member, fixedPoint, negated⟩ := fixedNormal dim hasAxis surface normal
    closedSurface unitNormal (binding data rows dim param positive)
  have atPoint : normal (Cartan.sigma point).val = -Cartan.Polar.reflectVector dim (normal point.val) := by
    rw [fixedPoint, negated, neg_neg]
  have reversed := propagate dim surface normal closedSurface connected preserved unitNormal
    ⟨point, member, atPoint⟩
  exact ⟨invariant, Cartan.Proof.cartan_coorientation_side_exchange dim hasAxis surface normal
    closedSurface connected preserved unitNormal reversed⟩

end Cartan.Glue
