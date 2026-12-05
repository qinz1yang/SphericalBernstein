import Mathlib

noncomputable section

namespace Cartan.SeparatedEvaluationDerivative

open Set Filter MeasureTheory
open scoped Topology

variable {Domain Range Test Index : Type*} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
  [NormedAddCommGroup Range] [NormedSpace ℝ Range] [CompleteSpace Range]
  [NormedAddCommGroup Test] [NormedSpace ℝ Test] [CompleteSpace Test]

theorem hasFDerivAt (evaluate : Index → Range →L[ℝ] Test)
    (separate : ∀ {left right : Range}, (∀ i, evaluate i left = evaluate i right) → left = right)
    (field : Domain → Range) (derivative : Domain → Domain →L[ℝ] Range) (cont : Continuous derivative)
    (evaluated : ∀ x i, HasFDerivAt (evaluate i ∘ field) ((evaluate i).comp (derivative x)) x)
    (base : Domain) : HasFDerivAt field (derivative base) base := by
  have remainder (step : Domain) : field (base + step) - field base - derivative base step =
      ∫ t in (0:ℝ)..1, (derivative (base + t • step) - derivative base) step := by
    let segment (t : ℝ) := base + t • step
    have segCont : Continuous segment := continuous_const.add (continuous_id.smul continuous_const)
    have intg : IntervalIntegrable (fun t => derivative (segment t) step) volume 0 1 :=
      ((cont.comp segCont).clm_apply continuous_const).intervalIntegrable ..
    change _ = ∫ t in (0:ℝ)..1, derivative (segment t) step - derivative base step
    rw [intervalIntegral.integral_sub intg (show IntervalIntegrable (fun _ => derivative base step) volume 0 1 from intervalIntegrable_const),
      intervalIntegral.integral_const, sub_zero, one_smul]
    congr 1
    apply separate
    intro i
    rw [map_sub, ← (evaluate i).intervalIntegral_comp_comm intg]
    have line (t : ℝ) : HasDerivAt segment step t := by
      simpa [segment] using ((hasDerivAt_id t).smul_const step).const_add base
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => evaluate i (field (segment t)))
      (fun t _ => (evaluated (segment t) i).comp_hasDerivAt t (line t))
      (((evaluate i).continuous.comp ((cont.comp segCont).clm_apply (continuous_const (y := step)))).intervalIntegrable 0 1)
    simpa only [segment, one_smul, zero_smul, add_zero, ContinuousLinearMap.comp_apply] using eq.symm
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro epsilon positive
  obtain ⟨delta, hd, controls⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := base)) epsilon positive
  filter_upwards [Metric.ball_mem_nhds (0 : Domain) hd] with step near
  rw [remainder]
  have estimate : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(derivative (base + t • step) - derivative base) step‖ ≤ epsilon * ‖step‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have small : dist (base + t • step) base < delta := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [Metric.mem_ball] using near)
    exact ((derivative (base + t • step) - derivative base).le_opNorm step).trans
      (mul_le_mul_of_nonneg_right (le_of_lt (by simpa [dist_eq_norm] using controls small)) (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const estimate

end Cartan.SeparatedEvaluationDerivative
