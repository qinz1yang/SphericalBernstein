import Cartan.Spec.folded_core_slab_distance_tensor
import Cartan.Spec.folded_prepared_slice_hessian_coefficients
import Cartan.Spec.folded_slab_meridian_acceleration_stability
import Cartan.Spec.folded_slab_fitted_time_meridian_form
import Cartan.Spec.folded_slab_parallel_form_perturbation
import Cartan.Spec.folded_slab_principal_distance_frame
import Cartan.Spec.folded_core_slab_reflected_offset_reader_closure

namespace Cartan.Glue

theorem folded_core_slab_distance_tensor :
    Cartan.Spec.folded_prepared_slice_hessian_coefficients →
    Cartan.Spec.folded_slab_meridian_acceleration_stability →
    Cartan.Spec.folded_slab_fitted_time_meridian_form →
    Cartan.Spec.folded_slab_parallel_form_perturbation →
    Cartan.Spec.folded_slab_principal_distance_frame →
    Cartan.Spec.folded_core_slab_reflected_offset_reader_closure →
    Cartan.Spec.folded_core_slab_distance_tensor := by
  intro coefficients stability fitted perturb principal extend moving dim dimension param tube cylinder
  have paramPos : 0 < param := by
    have realDim : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  have first := coefficients moving dim dimension tube cylinder (1 / 1000) (by norm_num)
  have second := stability moving dim dimension tube (1 / 1000) (by norm_num)
  obtain ⟨cutoff, positive, both⟩ := first.and second
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  obtain ⟨⟨_, regular, close, budget⟩, control⟩ := both rows force ready
  apply extend moving rows param (1301 / 1000) (1201 / 100)
  · exact fun logq radial => (control logq radial).1
  · intro distance reads logq radial label valid offset small rotation
    have signed : label ∈ SharpContinuation.labels :=
      ⟨by linarith [valid.1, Real.pi_pos], valid.2.le⟩
    have acceleration := (control logq radial).2 label signed
    obtain ⟨curvatures, _, gradient, _⟩ := close logq label valid
    have reference := fitted moving param paramPos tube cylinder logq label valid
    have actual := budget logq label valid
    exact principal param paramPos (Folded.roundSection moving rows) regular distance reads logq radial
      label valid offset small actual
      (perturb _ _ _ _ _ offset actual reference acceleration gradient (curvatures 0) small) rotation

end Cartan.Glue
