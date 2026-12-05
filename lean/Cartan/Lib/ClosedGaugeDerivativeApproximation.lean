import Cartan.Lib.PhysicalChordGauge
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section

open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology Convolution ContDiff

namespace Cartan.ClosedGaugeDerivativeApproximation

variable {amb : ℕ} {field : Vec amb → ℝ}

theorem approximate (regular : ContDiff ℝ 1 field) {region : Set (Vec amb)} (compact : IsCompact region)
    {error : ℝ} (positive : 0 < error) : ∃ smooth : Vec amb → ℝ, ContDiff ℝ 2 smooth ∧
      ∀ point ∈ region, ‖fderiv ℝ smooth point - fderiv ℝ field point‖ ≤ error := by
  obtain ⟨radius, covers⟩ := compact.isBounded.subset_ball (0 : Vec amb)
  let cutoff : ContDiffBump (0 : Vec amb) := ⟨|radius| + 1, |radius| + 2, by positivity, by linarith⟩
  let localized := fun point => cutoff point * field point
  have locReg : ContDiff ℝ 1 localized := cutoff.contDiff.mul regular
  have locComp : HasCompactSupport localized := HasCompactSupport.mul_right cutoff.hasCompactSupport
  have locEq (point) (inside : point ∈ region) : localized =ᶠ[𝓝 point] field := by
    have near := cutoff.eventuallyEq_one_of_mem_ball
      (ball_subset_ball (show radius ≤ cutoff.rIn by dsimp [cutoff]; linarith [le_abs_self radius]) (covers inside))
    exact near.mono fun base hb => by change cutoff base * field base = field base; rw [show cutoff base = 1 from hb, one_mul]
  have uniform := (locComp.fderiv ℝ).uniformContinuous_of_continuous (locReg.continuous_fderiv (by decide))
  obtain ⟨width, widthPos, close⟩ := Metric.uniformContinuous_iff.mp uniform error positive
  let bump : ContDiffBump (0 : Vec amb) := ⟨width / 2, width, by positivity, by linarith⟩
  let smooth := bump.normed volume ⋆[lsmul ℝ ℝ, volume] localized
  refine ⟨smooth, bump.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    bump.contDiff_normed locReg.continuous.locallyIntegrable, ?_⟩
  intro point inside
  have derivEq := (locComp.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ) (bump.continuous_normed (μ := volume)).locallyIntegrable
    locReg point).fderiv
  change fderiv ℝ smooth point = (bump.normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ localized)) point at derivEq
  rw [derivEq, ← (locEq point inside).fderiv_eq, ← dist_eq_norm]
  exact bump.dist_normed_convolution_le (locReg.continuous_fderiv (by decide)).aestronglyMeasurable
    (fun base hb => (close (mem_ball.mp hb)).le)

end Cartan.ClosedGaugeDerivativeApproximation
