import Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate
import Cartan.Spec.round_schauder_graph_atlas
import Cartan.Spec.round_jacobi_graph_chart_data
import Cartan.Spec.linear_ball_full_exponent_schauder
import Cartan.Spec.round_collar_chart_jet_reconstruction

namespace Cartan.Glue

theorem round_signed_jacobi_smooth_schauder_estimate :
    Cartan.Spec.round_schauder_graph_atlas → Cartan.Spec.round_jacobi_graph_chart_data →
      Cartan.Spec.linear_ball_full_exponent_schauder →
      Cartan.Spec.round_collar_chart_jet_reconstruction →
      Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate := by
  classical
  intro atlas_exists chart_data interior reconstruct
  intro dim surface normal force time signedSurface signedForce collar operator action
  obtain ⟨atlas⟩ := atlas_exists dim surface signedSurface.closed
  obtain ⟨extension, extension_pos, extension_bound⟩ := reconstruct dim surface collar atlas
  choose lower upper cap principal drift potential lower_pos upper_ge cap_nonneg
    principal_bound drift_bound potential_bound data using
    chart_data dim surface normal force time signedSurface.unit signedForce collar operator action atlas
  have dim_gt : 2 < dim + 4 := by omega
  choose localConstant local_pos local_bound using
    fun index => interior (dim + 4) dim_gt (lower index) (upper index) (cap index)
      (lower_pos index) (upper_ge index) (cap_nonneg index)
  let factor := fun index => localConstant index * max (cap index) 1
  have factor_nonneg (index : Fin atlas.count) : 0 ≤ factor index :=
    mul_nonneg (local_pos index).le ((zero_le_one' ℝ).trans (le_max_right _ _))
  let uniform := 1 + ∑ index, factor index
  have uniform_pos : 0 < uniform := by
    dsimp [uniform]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun index _ => factor_nonneg index)
  have factor_le (index : Fin atlas.count) : factor index ≤ uniform :=
    (Finset.single_le_sum (fun other _ => factor_nonneg other) (Finset.mem_univ index)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨extension * uniform, mul_pos extension_pos uniform_pos, ?_⟩
  intro height bound smooth trace_bound
  obtain ⟨point, point_mem⟩ := signedSurface.closed.1
  have bound_nonneg : 0 ≤ bound :=
    (abs_nonneg _).trans (trace_bound point.val ⟨point, point_mem, rfl⟩)
  have total_nonneg : 0 ≤ ‖operator height‖ + bound := add_nonneg (norm_nonneg _) bound_nonneg
  rw [mul_assoc]
  apply extension_bound height _ (mul_nonneg uniform_pos.le total_nonneg)
  intro index
  obtain ⟨equation, load_bound, supremum⟩ := data index height smooth bound trace_bound
  have estimate := local_bound index (principal index) (drift index) (potential index) _ _ _ _
    (mul_nonneg (cap_nonneg index) (norm_nonneg _)) bound_nonneg (principal_bound index)
    (drift_bound index) (potential_bound index) equation load_bound supremum
  have scaled : localConstant index * (cap index * ‖operator height‖ + bound) ≤
      uniform * (‖operator height‖ + bound) := by
    calc
      _ ≤ localConstant index * (max (cap index) 1 * (‖operator height‖ + bound)) := by
        apply mul_le_mul_of_nonneg_left _ (local_pos index).le
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (cap index) 1) bound_nonneg)
      _ = factor index * (‖operator height‖ + bound) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (factor_le index) total_nonneg
  exact ⟨estimate.regular, fun degree allowed point member =>
    (estimate.bounded degree allowed point member).trans scaled,
    fun left left_mem right right_mem => (estimate.holder left left_mem right right_mem).trans
      (mul_le_mul_of_nonneg_right scaled (Real.rpow_nonneg (norm_nonneg _) _))⟩

end Cartan.Glue
