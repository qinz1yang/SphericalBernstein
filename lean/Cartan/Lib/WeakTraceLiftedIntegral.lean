import Cartan.Lib.WeakTraceLiftMass
import Cartan.Lib.WeakTracePotentialLift

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Lift Cartan.WeakTracePotentialLift Cartan.WeakTraceLiftMass
open Metric MeasureTheory
open scoped ContDiff Topology

namespace Cartan.WeakTraceLiftedIntegral

variable {dim : ℕ}

theorem closed_tail_mem {center : Space dim} {radius : ℝ} {point : Space (dim + 1)}
    (mem : point ∈ closedBall (Lift.insert center) radius) : tail point ∈ closedBall center radius := by
  have small := (tail_norm_le (point - Lift.insert center)).trans mem
  simpa only [mem_closedBall, dist_eq_norm, map_sub, tail_insert] using small

def liftedMassSq (dim : ℕ) (radius massSq : ℝ) : ℝ :=
  let length := volume.real (ball (0 : ℝ) radius)
  length * (2 * (length * (4 * massSq)) + 2 * volume.real (ball (0 : Space (dim+1)) radius))

theorem total_mass {center : Space dim} {radius massSq : ℝ} {value : Space dim → ℝ}
    (small : radius ≤ 1) (reg : ∀ point ∈ closedBall center radius, ContDiffAt ℝ ∞ value point)
    (energy : (∫ point in ball center radius, value point ^ 2) ≤ massSq) :
    (∫ point in ball (Lift.insert (Lift.insert center)) radius, totalValue value point ^ 2) ≤
      liftedMassSq dim radius massSq := by
  let site₁ := Lift.insert center
  let site₂ := Lift.insert site₁
  let dom := ball center radius
  let dom₁ := ball site₁ radius
  let dom₂ := ball site₂ radius
  let length := volume.real (ball (0 : ℝ) radius)
  have firstReg (point) (mem : point ∈ closedBall site₁ radius) := firstValue_smoothAt (reg _ (closed_tail_mem mem))
  have sqInt : IntegrableOn (fun point => value point ^ 2) dom :=
    (memLp_on_ball_of_continuousOn_closedBall (fun point mem => (reg point mem).continuousAt.continuousWithinAt)).integrable_sq
  have firstInt : IntegrableOn (fun point => firstValue value point ^ 2) dom₁ := (memLp_on_ball_of_continuousOn_closedBall
    (fun point mem => (firstReg point mem).continuousAt.continuousWithinAt)).integrable_sq
  have totalInt : IntegrableOn (fun point => totalValue value point ^ 2) dom₂ := (memLp_on_ball_of_continuousOn_closedBall
    (fun point mem => (totalValue_smoothAt (reg _ (closed_tail_mem (closed_tail_mem mem)))).continuousAt.continuousWithinAt)).integrable_sq
  have tailFirstInt : IntegrableOn (fun point : Space (dim+1) => 4 * value (tail point)^2) dom₁ := by
    apply ContinuousOn.integrableOn_of_subset_isCompact _ (isCompact_closedBall site₁ radius) measurableSet_ball ball_subset_closedBall measure_ball_ne_top
    exact fun point mem => continuousWithinAt_const.mul (((reg _ (closed_tail_mem mem)).continuousAt.comp tail.continuous.continuousAt).pow 2).continuousWithinAt
  have firstEnergy : (∫ point in dom₁, firstValue value point ^ 2) ≤ length * (4 * massSq) := by
    calc
      _ ≤ ∫ point in dom₁, 4 * value (tail point) ^ 2 := by
        apply setIntegral_mono_on firstInt tailFirstInt measurableSet_ball
        intro point mem
        have headSmall := (vertical_lt mem).le.trans small
        have absFactor : |factor point| ≤ 2 := (abs_add_le ..).trans (by rw [abs_one]; linarith)
        have factorSq := pow_le_pow_left₀ (abs_nonneg _) absFactor 2
        rw [firstValue, mul_pow]; rw [sq_abs] at factorSq
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := (tail_integral_le center radius (fun point => 4 * value point ^ 2)
        (sqInt.const_mul 4) (fun point => by positivity)).trans (by
          rw [integral_const_mul]; gcongr)
  have tailTotalInt : IntegrableOn (fun point : Space ((dim+1)+1) => 2 * firstValue value (tail point)^2 + 2) dom₂ := by
    apply ContinuousOn.integrableOn_of_subset_isCompact _ (isCompact_closedBall site₂ radius) measurableSet_ball ball_subset_closedBall measure_ball_ne_top
    intro point mem
    exact ((continuousWithinAt_const.mul (((firstReg _ (closed_tail_mem mem)).continuousAt.comp tail.continuous.continuousAt).pow 2).continuousWithinAt).add continuousWithinAt_const)
  have intConst : IntegrableOn (fun _ : Space (dim+1) => (2 : ℝ)) dom₁ := integrableOn_const measure_ball_ne_top
  have majorInt : IntegrableOn (fun point => 2 * firstValue value point ^ 2 + 2) dom₁ :=
    (firstInt.const_mul 2).add intConst
  calc
    _ ≤ ∫ point in dom₂, 2 * firstValue value (tail point) ^ 2 + 2 := by
      apply setIntegral_mono_on totalInt tailTotalInt measurableSet_ball
      intro point mem
      have headSmall := pow_le_pow_left₀ (abs_nonneg _) ((vertical_lt mem).le.trans small) 2
      rw [sq_abs, one_pow] at headSmall
      change (firstValue value (tail point) + point 0)^2 ≤ _
      nlinarith [sq_nonneg (firstValue value (tail point) - point 0)]
    _ ≤ _ := (tail_integral_le site₁ radius (fun point => 2 * firstValue value point ^ 2 + 2)
      majorInt (fun point => by positivity)).trans (by
        rw [integral_add (firstInt.const_mul 2) intConst, integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.addHaar_real_ball_center volume site₁]
        dsimp only [liftedMassSq]
        rw [mul_comm _ (2 : ℝ)]
        gcongr)

end Cartan.WeakTraceLiftedIntegral
