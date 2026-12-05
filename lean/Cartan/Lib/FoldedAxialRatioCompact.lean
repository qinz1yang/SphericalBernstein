import Cartan.Lib.FoldedClosedVolumeRatio
import Cartan.Lib.SignedFocalAreaRadial

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Cartan.FoldedAxialRatioCompact

open Folded FoldedCenterPreparation FoldedSignedParallelCoordinates FoldedSignedAxialSlice
open FoldedPhysicalParallelCoordinates FoldedClosedVolumeRatio SignedFocalAreaRadial

theorem compact_differential_bound {Source Target : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℝ Source] [FiniteDimensional ℝ Source]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {domain : Set Source} (compact : IsCompact domain) {scalar : Source → ℝ} {chart : Source → Target}
    (regular : ∀ point ∈ domain, ContDiffAt ℝ ∞ scalar point ∧ ContDiffAt ℝ ∞ chart point ∧
      Injective (fderiv ℝ chart point)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point ∈ domain, ∀ vel,
      ‖fderiv ℝ scalar point vel‖ ≤ bound * ‖fderiv ℝ chart point vel‖ := by
  let unit := sphere (0 : Source) 1
  let quotient := fun pair : Source × Source =>
    ‖fderiv ℝ scalar pair.1 pair.2‖ / ‖fderiv ℝ chart pair.1 pair.2‖
  have cont : ContinuousOn quotient (domain ×ˢ unit) := by
    intro pair mem
    obtain ⟨first, second, rank⟩ := regular pair.1 mem.1
    have unitNorm : ‖pair.2‖ = 1 := by simpa [unit, mem_sphere, dist_zero_right] using mem.2
    have nonzero : fderiv ℝ chart pair.1 pair.2 ≠ 0 := fun eq => by
      have zero := rank (eq.trans (map_zero _).symm)
      simp [zero] at unitNorm
    exact ((((first.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_apply continuousAt_snd).norm.div
      (((second.continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_apply continuousAt_snd).norm
      (norm_ne_zero_iff.mpr nonzero)).continuousWithinAt
  obtain ⟨upper, bounds⟩ := (compact.prod (isCompact_sphere (0 : Source) 1)).exists_bound_of_continuousOn cont
  refine ⟨max 0 upper, le_max_left .., ?_⟩
  intro point inside vel
  by_cases zero : vel = 0
  · simp [zero]
  let dir := ‖vel‖⁻¹ • vel
  have normDir : ‖dir‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) zero
  have member : (point,dir) ∈ domain ×ˢ unit := ⟨inside, by simpa [unit, mem_sphere, dist_zero_right] using normDir⟩
  have bottom : 0 < ‖fderiv ℝ chart point dir‖ := norm_pos_iff.mpr fun eq => by
    have vanish := (regular point inside).2.2 (eq.trans (map_zero _).symm)
    simp [vanish] at normDir
  have quotientBound := (le_abs_self (quotient (point,dir))).trans ((bounds _ member).trans (le_max_right 0 upper))
  have atDir := (div_le_iff₀ bottom).mp quotientBound
  have scale : ‖vel‖ • dir = vel := smul_inv_smul₀ (norm_ne_zero_iff.mpr zero) _
  calc
    ‖fderiv ℝ scalar point vel‖ = ‖vel‖ * ‖fderiv ℝ scalar point dir‖ := by
      conv_lhs => rw [← scale]
      rw [map_smul, norm_smul, norm_norm]
    _ ≤ ‖vel‖ * (max 0 upper * ‖fderiv ℝ chart point dir‖) := mul_le_mul_of_nonneg_left atDir (norm_nonneg _)
    _ = max 0 upper * ‖fderiv ℝ chart point vel‖ := by
      conv_rhs => rw [← scale, map_smul, norm_smul, norm_norm]
      ring

def domain := (compactRadius '' Icc (0 : ℝ) 1) ×ˢ
  (Icc (0 : ℝ) (Real.pi / 6) ×ˢ Icc (-(1 / 2 ^ 18 : ℝ)) (1 / 2 ^ 18))

theorem regular_on {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {point : Parameter} (mem : point ∈ domain) : ContDiffAt ℝ ∞ (closedRatio data rows) point ∧
      ContDiffAt ℝ ∞ (chart (signedAngular data rows)) point ∧ Injective (fderiv ℝ (chart (signedAngular data rows)) point) := by
  obtain ⟨radius, _, eq⟩ := mem.1
  have small : point.1 ^ 2 < 1 := eq ▸ compactRadius_bound radius
  have height := abs_le.mpr mem.2.2
  have label : point.2.1 ∈ FoldedSquareTube.labels := ⟨by linarith [mem.2.1.1, Real.pi_pos], mem.2.1.2⟩
  have reg := FoldedCompactChartRecovery.signed_chart_regular tube rows caps buffer point small label height
  exact ⟨(closedRatio_facts tube rows caps buffer small mem.2.1 height).2, reg.1.self_of_nhds, reg.2⟩

theorem bounded_on {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point ∈ domain, ∀ vel,
      ‖fderiv ℝ (closedRatio data rows) point vel‖ ≤ bound * ‖fderiv ℝ (chart (signedAngular data rows)) point vel‖ :=
  compact_differential_bound ((isCompact_Icc.image compactRadius_smooth.continuous).prod (isCompact_Icc.prod isCompact_Icc))
    (fun _ inside => regular_on tube caps buffer inside)

theorem axis_rate_bound {param : ℝ} (positive : 0 < param) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ time ≤ 0,
      |deriv timeAxis time| ≤ bound * |(timeRate param time)⁻¹| := by
  have continuous : Continuous (fun radius => deriv compactRadius radius * speed param radius) :=
    (compactRadius_smooth.continuous_deriv (by simp)).mul (speed_smooth positive).continuous
  obtain ⟨upper, hupper⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn continuous.continuousOn
  refine ⟨max 1 upper, le_max_left .., ?_⟩
  intro time nonpos
  let radius := Real.exp time
  have hr : 0 < radius := Real.exp_pos time
  have one : radius ≤ 1 := Real.exp_le_one_iff.mpr nonpos
  have derivation := (compactRadius_smooth.differentiable (by simp) radius).hasDerivAt.comp time (Real.hasDerivAt_exp time)
  have axisEq : deriv timeAxis time = deriv compactRadius radius * radius := by
    simpa only [comp_def, compactRadius_exp] using derivation.deriv
  have rateEq : timeRate param time = speed param radius / radius := by
    simpa only [radius, Real.log_exp] using rate_at_log positive hr
  have speedPos := speed_pos positive radius
  rw [axisEq, rateEq, inv_div, abs_div, abs_of_pos hr, abs_of_pos speedPos, abs_mul, abs_of_pos hr]
  have estimate := (hupper radius ⟨hr.le, one⟩).trans (le_max_right 1 upper)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos speedPos] at estimate
  rw [← mul_div_assoc, le_div_iff₀ speedPos]
  nlinarith only [mul_le_mul_of_nonneg_right estimate hr.le]

end Cartan.FoldedAxialRatioCompact
