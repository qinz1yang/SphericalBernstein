import Cartan.Spec.round_stationarity_iff_weak_mean_zero
import Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite
import Cartan.Spec.round_closed_surface_sphere_diffeomorph_image
import Cartan.Spec.round_sphere_flow_tangent_velocity_extension
import Cartan.Spec.round_sphere_projected_field_admissible_flow
import Cartan.Spec.round_ambient_flow_area_first_variation_divergence
import Cartan.Spec.round_closed_surface_projected_divergence_integral

namespace Cartan.Glue

/-- The tangential projection `x ↦ W x - ⟪W x, x⟫ x` of a smooth field is smooth. -/
theorem round_stationarity_iff_weak_mean_zero_projected_smooth {k : ℕ}
    (field : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6))
    (smooth : ContDiff ℝ Cartan.Round.smoothOrder field) :
    ContDiff ℝ Cartan.Round.smoothOrder
      (fun position => field position - inner ℝ (field position) position • position) :=
  smooth.sub ((smooth.inner ℝ contDiff_id).smul contDiff_id)

theorem round_stationarity_iff_weak_mean_zero :
    Cartan.Spec.round_closed_surface_hausdorff_mass_pos_finite →
    Cartan.Spec.round_closed_surface_sphere_diffeomorph_image →
    Cartan.Spec.round_sphere_flow_tangent_velocity_extension →
    Cartan.Spec.round_sphere_projected_field_admissible_flow →
    Cartan.Spec.round_ambient_flow_area_first_variation_divergence →
    Cartan.Spec.round_closed_surface_projected_divergence_integral →
    Cartan.Spec.round_stationarity_iff_weak_mean_zero := by
  intro mass image extend generate variation divergence areaFormula k surface closed
  obtain ⟨pos, fin⟩ := mass areaFormula k surface closed
  constructor
  · -- stationary → WeakMeanZero: test each field through the family it generates
    intro stat field smooth
    obtain ⟨flow, flow0, joint, velocity⟩ := generate k field smooth
    have first := variation mass image areaFormula k surface closed flow flow0 joint _
      (round_stationarity_iff_weak_mean_zero_projected_smooth field smooth)
      (fun point _ => velocity point)
    rw [divergence mass areaFormula k surface closed field smooth] at first
    have zero := (stat.2.2 flow flow0 joint).2
    have := first.unique zero
    simpa using this
  · -- WeakMeanZero → stationary: the velocity of each family is a projected test field
    intro weak
    refine ⟨pos, fin, fun flow flow0 joint =>
      ⟨fun time => (mass areaFormula k _ (image k surface closed (flow time))).2, ?_⟩⟩
    obtain ⟨field, smooth, velocity⟩ := extend k flow flow0 joint
    have first := variation mass image areaFormula k surface closed flow flow0 joint _
      (round_stationarity_iff_weak_mean_zero_projected_smooth field smooth)
      (fun point _ => velocity point)
    rw [divergence mass areaFormula k surface closed field smooth, weak field smooth,
      neg_zero] at first
    exact first

end Cartan.Glue
