import Cartan.Lib.InteriorJetAveraging

noncomputable section

open Cartan.DivergenceJets Cartan.InteriorJetAveraging Metric MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.InteriorMollifierBounds

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem difference_bound {field : Space dim → Target} (continuous : Continuous field)
    {scale cap : ℝ} {point other : Space dim}
    (bound : ∀ shift : Space dim, ‖shift‖ < 1 →
      ‖field (point - scale • shift) - field (other - scale • shift)‖ ≤ cap) :
    ‖average scale field point - average scale field other‖ ≤ cap := by
  unfold InteriorJetAveraging.average
  rw [← integral_sub (integrable_average continuous scale point) (integrable_average continuous scale other)]
  calc
    _ ≤ ∫ shift : Space dim, weight dim shift * cap := by
      apply norm_integral_le_of_norm_le (weight_integrable.mul_const cap)
      filter_upwards with shift
      rw [← smul_sub]
      by_cases zero : weight dim shift = 0
      · simp [zero]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
        exact mul_le_mul_of_nonneg_left (bound shift (weight_support zero)) (weight_nonneg _)
    _ = cap := by rw [integral_mul_const, integral_weight, one_mul]

theorem uniform_limit [CompleteSpace Target] {field : Space dim → Target} (uniform : UniformContinuous field)
    {scales : ℕ → ℝ} (shrinks : Tendsto scales atTop (𝓝 0)) :
    TendstoUniformly (fun index => average (scales index) field) field atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro tolerance positive
  obtain ⟨radius, radiusPos, modulus⟩ := Metric.uniformContinuous_iff.mp uniform (tolerance / 2) (half_pos positive)
  filter_upwards [shrinks (ball_mem_nhds 0 radiusPos)] with index small
  intro point
  rw [dist_comm, dist_eq_norm, average_sub_const uniform.continuous]
  apply lt_of_le_of_lt (norm_average_le _) (half_lt_self positive)
  intro shift shiftSmall
  rw [← dist_eq_norm]
  apply (modulus ?_).le
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) shiftSmall.le).trans_lt (mem_ball_zero_iff.mp small)

end Cartan.InteriorMollifierBounds
