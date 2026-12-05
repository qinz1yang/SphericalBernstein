import Cartan.Spec.binding_disk_flat_first_jet_bounds

namespace Cartan.Proof

open Metric

theorem binding_disk_flat_first_jet_bounds : Cartan.Spec.binding_disk_flat_first_jet_bounds := by
  intro width widthPos bound boundPos scalar disk matrix hmatrix
  have smoothAt : ∀ point ∈ ball (0 : Vec 5) width, ContDiffAt ℝ 2 scalar point := by
    intro point hpoint
    exact (disk.smooth.contDiffAt (isOpen_ball.mem_nhds hpoint)).of_le (by decide)
  have scalarDiff : ∀ point ∈ ball (0 : Vec 5) width, DifferentiableAt ℝ scalar point :=
    fun point hpoint => (smoothAt point hpoint).differentiableAt (by decide)
  have gradDiff : ∀ point ∈ ball (0 : Vec 5) width,
      DifferentiableAt ℝ (fderiv ℝ scalar) point := fun point hpoint =>
    ((smoothAt point hpoint).fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hessianBound : ∀ point ∈ ball (0 : Vec 5) width,
      ‖fderiv ℝ (fderiv ℝ scalar) point‖ ≤ bound := by
    intro point hpoint
    calc
      ‖fderiv ℝ (fderiv ℝ scalar) point‖ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ scalar) point‖ :=
        (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ 2 scalar point‖ := norm_iteratedFDeriv_fderiv (n := 1)
      _ ≤ bound := disk.hessian point hpoint
  have gradBound : ∀ point ∈ ball (0 : Vec 5) width, ‖fderiv ℝ scalar point‖ ≤ bound * ‖point‖ := by
    intro point hpoint
    simpa only [disk.flat, sub_zero] using
      (convex_ball (0 : Vec 5) width).norm_image_sub_le_of_norm_fderiv_le gradDiff hessianBound
        (mem_ball_self widthPos) hpoint
  refine ⟨scalarDiff matrix hmatrix, gradBound matrix hmatrix, ?_⟩
  have inside : closedBall (0 : Vec 5) ‖matrix‖ ⊆ ball 0 width :=
    closedBall_subset_ball (by simpa only [mem_ball, dist_zero_right] using hmatrix)
  have uniformBound : ∀ point ∈ closedBall (0 : Vec 5) ‖matrix‖,
      ‖fderiv ℝ scalar point‖ ≤ bound * ‖matrix‖ := by
    intro point hpoint
    exact (gradBound point (inside hpoint)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_zero_right] using hpoint) boundPos.le)
  have estimate := (convex_closedBall (0 : Vec 5) ‖matrix‖).norm_image_sub_le_of_norm_fderiv_le
    (fun point hpoint => scalarDiff point (inside hpoint)) uniformBound
    (mem_closedBall_self (norm_nonneg matrix)) (show matrix ∈ closedBall 0 ‖matrix‖ by
      simp [mem_closedBall])
  simpa only [disk.origin, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using estimate

end Cartan.Proof
