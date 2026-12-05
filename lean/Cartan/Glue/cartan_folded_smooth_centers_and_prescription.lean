import Cartan.Spec.cartan_folded_smooth_centers_and_prescription
import Cartan.Spec.cartan_folded_rows_smooth_relative
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.cartan_folded_buffered_orbit_embedding
import Cartan.Spec.cartan_folded_orbit_signed_sides
import Cartan.Spec.cartan_folded_binding_cutoff_error
import Cartan.Spec.cartan_folded_angular_force_splice

namespace Cartan.Glue

open Folded FoldedCenterPreparation

theorem cartan_folded_smooth_centers_and_prescription :
    Spec.cartan_folded_rows_smooth_relative →
    Spec.cartan_folded_smoothed_slice_buffer →
    Spec.cartan_folded_buffered_orbit_embedding →
    Spec.cartan_folded_orbit_signed_sides →
    Spec.cartan_folded_binding_cutoff_error →
    Spec.cartan_folded_angular_force_splice →
    Spec.cartan_folded_smooth_centers_and_prescription := by
  intro smoothRows stableBuffer lift signs localError splice data dim dimension tube tolerance positive
  let param := 3 / ((dim : ℝ) - 1)
  obtain ⟨bound, positiveBound, stable⟩ := stableBuffer data dim dimension tube
  obtain ⟨rows, caps, jets⟩ := smoothRows data param (min tolerance bound) (lt_min positive positiveBound)
  have buffer := stable rows caps (fun band order orderBound value interior =>
    (jets band order orderBound value interior).trans_le (min_le_right _ _))
  have embedding := lift data dim dimension tube rows caps buffer
  obtain ⟨invariance, sides⟩ := signs data dim dimension rows embedding
  obtain ⟨scale, positiveScale, core, signedCore, small⟩ :=
    localError data dim dimension tube rows caps buffer tolerance positive
  obtain ⟨force, signedForce, equalGerms⟩ :=
    splice data dim dimension tube rows caps buffer scale positiveScale core signedCore
  refine ⟨rows, force, ?_, embedding, invariance, sides, signedForce.1, signedForce.2.1,
    signedForce.2.2, densityBounds_of_equalTubeGerms equalGerms small⟩
  intro band
  exact ⟨(caps band).1, (caps band).2, fun order orderBound value interior =>
    (jets band order orderBound value interior).trans_le (min_le_left _ _)⟩

end Cartan.Glue
