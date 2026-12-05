import Cartan.Spec.cartan_meridian_seam_weighted_poincare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set
open scoped Topology

namespace Cartan.Proof

theorem cartan_meridian_seam_weighted_poincare :
    Cartan.Spec.cartan_meridian_seam_weighted_poincare := by
  intro test smooth zero
  let wall : ℝ := Real.pi / 6
  let weight : ℝ → ℝ := fun angle => Real.cos (3 * angle)
  let mode : ℝ → ℝ := fun angle => Real.sin (3 * angle)
  let energy : ℝ → ℝ := fun angle =>
    weight angle * (deriv test angle ^ 2 - 18 * test angle ^ 2)
  let boundary : ℝ → ℝ := fun angle => 3 * weight angle ^ 2 * test angle ^ 2 / mode angle
  let corrected : ℝ → ℝ := fun angle => (∫ point in (0 : ℝ)..angle, energy point) - boundary angle
  have wall_pos : 0 < wall := div_pos Real.pi_pos (by norm_num)
  have wall_angle : 3 * wall = Real.pi / 2 := by dsimp [wall]; ring
  have angle_deriv (angle : ℝ) : HasDerivAt (fun point : ℝ => 3 * point) 3 angle := by
    simpa using (hasDerivAt_id angle).const_mul (3 : ℝ)
  have weight_deriv (angle : ℝ) : HasDerivAt weight (-mode angle * 3) angle :=
    (Real.hasDerivAt_cos (3 * angle)).comp angle (angle_deriv angle)
  have mode_deriv (angle : ℝ) : HasDerivAt mode (weight angle * 3) angle :=
    (Real.hasDerivAt_sin (3 * angle)).comp angle (angle_deriv angle)
  have test_deriv (angle : ℝ) : HasDerivAt test (deriv test angle) angle :=
    (smooth.differentiable (by norm_num) angle).hasDerivAt
  have weight_zero : weight 0 = 1 := by simp [weight]
  have mode_zero : mode 0 = 0 := by simp [mode]
  have mode_pos {angle : ℝ} (lower : 0 < angle) (upper : angle ≤ wall) :
      0 < mode angle := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have half : 3 * angle ≤ Real.pi / 2 := wall_angle ▸ mul_le_mul_of_nonneg_left upper (by norm_num)
    linarith [Real.pi_pos]
  have weight_nonneg {angle : ℝ} (lower : 0 ≤ angle) (upper : angle ≤ wall) :
      0 ≤ weight angle := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  have boundary_at_zero : ContinuousAt boundary 0 := by
    apply continuousWithinAt_compl_self.mp
    have test_slope : Tendsto (fun angle => angle⁻¹ * test angle) (𝓝[≠] 0) (𝓝 (deriv test 0)) := by
      simpa [zero, smul_eq_mul] using (test_deriv 0).tendsto_slope_zero
    have mode_slope : Tendsto (fun angle => angle⁻¹ * mode angle) (𝓝[≠] 0) (𝓝 3) := by
      simpa [mode_zero, weight_zero, smul_eq_mul] using (mode_deriv 0).tendsto_slope_zero
    have ratio : Tendsto (fun angle => test angle / mode angle) (𝓝[≠] 0) (𝓝 (deriv test 0 / 3)) := by
      refine (test_slope.div mode_slope (by norm_num)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with angle hangle
      have angle_ne : angle ≠ 0 := hangle
      exact mul_div_mul_left _ _ (inv_ne_zero angle_ne)
    have test_lim : Tendsto test (𝓝[≠] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt, zero] using
        (test_deriv 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    have weight_lim : Tendsto weight (𝓝[≠] 0) (𝓝 1) := by
      simpa only [ContinuousWithinAt, weight_zero] using
        (weight_deriv 0).continuousAt.continuousWithinAt (s := {0}ᶜ)
    change Tendsto boundary (𝓝[≠] 0) (𝓝 (boundary 0))
    have lim := ((tendsto_const_nhds (x := (3 : ℝ))).mul (weight_lim.pow 2)).mul (ratio.mul test_lim)
    simp only [mul_zero, boundary, zero, pow_two, zero_div] at lim ⊢
    refine lim.congr' (Filter.Eventually.of_forall fun angle => ?_)
    ring
  have boundary_deriv (angle : ℝ) (nonzero : mode angle ≠ 0) :
      HasDerivAt boundary
        (-18 * weight angle * test angle ^ 2 +
          6 * weight angle ^ 2 * test angle * deriv test angle / mode angle -
          9 * weight angle ^ 3 * test angle ^ 2 / mode angle ^ 2) angle := by
    convert ((((weight_deriv angle).pow 2).const_mul 3).mul ((test_deriv angle).pow 2)).div
      (mode_deriv angle) nonzero using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    <;> ring
  have energy_cont : Continuous energy :=
    (continuous_iff_continuousAt.mpr fun angle => (weight_deriv angle).continuousAt).mul
      ((smooth.continuous_deriv (by norm_num)).pow 2 |>.sub
        ((continuous_const : Continuous fun _ : ℝ => (18 : ℝ)).mul (smooth.continuous.pow 2)))
  have primitive_deriv (angle : ℝ) :
      HasDerivAt (fun endpoint => ∫ point in (0 : ℝ)..endpoint, energy point) (energy angle) angle :=
    intervalIntegral.integral_hasDerivAt_right (energy_cont.intervalIntegrable _ _)
      energy_cont.stronglyMeasurable.stronglyMeasurableAtFilter energy_cont.continuousAt
  have corrected_cont : ContinuousOn corrected (Icc 0 wall) := by
    intro angle hangle
    apply (primitive_deriv angle).continuousAt.continuousWithinAt.sub
    rcases eq_or_lt_of_le hangle.1 with same | lower
    · subst angle
      exact boundary_at_zero.continuousWithinAt
    · exact (boundary_deriv angle (mode_pos lower hangle.2).ne').continuousAt.continuousWithinAt
  have corrected_deriv (angle : ℝ) (hangle : angle ∈ _root_.interior (Icc 0 wall)) :
      HasDerivAt corrected
        (weight angle * (deriv test angle - 3 * weight angle * test angle / mode angle) ^ 2)
        angle := by
    rw [interior_Icc] at hangle
    have nonzero := (mode_pos hangle.1 hangle.2.le).ne'
    convert (primitive_deriv angle).sub (boundary_deriv angle nonzero) using 1
    dsimp [energy]
    field_simp
    <;> ring
  have corrected_mono : MonotoneOn corrected (Icc 0 wall) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) corrected_cont
      (fun angle hangle => (corrected_deriv angle hangle).hasDerivWithinAt) (by
        intro angle hangle
        rw [interior_Icc] at hangle
        exact mul_nonneg (weight_nonneg hangle.1.le hangle.2.le) (sq_nonneg _))
  have compare := corrected_mono (left_mem_Icc.mpr wall_pos.le) (right_mem_Icc.mpr wall_pos.le) wall_pos.le
  have weight_wall : weight wall = 0 := by simp [weight, wall_angle]
  simpa [corrected, boundary, zero, weight_wall] using compare

end Cartan.Proof
