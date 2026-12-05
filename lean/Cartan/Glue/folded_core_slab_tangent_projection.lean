import Cartan.Spec.folded_core_slab_tangent_projection
import Cartan.Spec.folded_slab_signed_ray_frames
import Cartan.Spec.folded_slab_reflected_height_jet
import Cartan.Spec.folded_slab_principal_orbit_covector
import Cartan.Spec.folded_slab_meridian_height_covector
import Cartan.Spec.folded_slab_fixed_offset_closure
import Cartan.Spec.angular_level_projection_of_gradient_difference

namespace Cartan.Glue

theorem folded_core_slab_tangent_projection :
    Cartan.Spec.folded_slab_signed_ray_frames →
    Cartan.Spec.folded_slab_reflected_height_jet →
    Cartan.Spec.folded_slab_principal_orbit_covector →
    Cartan.Spec.folded_slab_meridian_height_covector →
    Cartan.Spec.folded_slab_fixed_offset_closure →
    Cartan.Spec.angular_level_projection_of_gradient_difference →
    Cartan.Spec.folded_core_slab_tangent_projection := by
  intro prepare signedJet orbit meridian closeLabels project moving dim dimension
  let param := SharpContinuation.parameter dim
  have paramPos : 0 < param := by
    have lower : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff, positive, centers⟩ := prepare moving dim dimension tube cylinder
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready height smooth odd gate graph model point member
  apply project 6 graph point (1 / 16) member.1 (by norm_num)
  obtain ⟨logq, radial, label, valid, rotation, same⟩ := model.covers point member
  rw [same]
  let sectionMap := Folded.roundSection moving rows
  let offset := height logq label
  have small : |offset| ≤ 1 / 2 ^ 23 := gate.1 logq label valid
  have room : |offset| < 1 / 2 ^ 22 := small.trans_lt (by norm_num)
  have openRadial : Real.exp logq ∈ Set.Ioo (1 / 4) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  obtain ⟨continuousRay, regular⟩ := centers rows force ready logq radial
  let curve := fun angle => FoldedCoreSlab.ray param sectionMap logq angle offset rotation
  refine closeLabels 6 graph curve (1 / 16) (continuousRay offset rotation small)
    (fun angle inside => (model.rays logq openRadial angle inside offset room rotation).1) ?_ label valid
  intro angle interior
  have angleValid : angle ∈ SharpContinuation.labels :=
    ⟨(abs_lt.mp interior.2).1.le, (abs_lt.mp interior.2).2.le⟩
  obtain ⟨frame, budget, gaps⟩ := regular angle interior
  obtain ⟨heightDiff, slope⟩ := signedJet moving rows param height smooth odd gate logq angle
    interior frame.positionDiff
  have inPlane := orbit param sectionMap height graph model logq openRadial angle angleValid
    offset room (gaps offset small) rotation
  have estimate := meridian param sectionMap height graph paramPos model logq openRadial angle
    interior frame budget heightDiff offset small rotation inPlane
  exact estimate.trans ((mul_le_mul_of_nonneg_left slope (by norm_num : (0 : ℝ) ≤ 131 / 100)).trans
    (by norm_num))

end Cartan.Glue
