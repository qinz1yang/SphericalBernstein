import Cartan.Lib.FoldedOuterMeridian
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.SignedFocalAreaRadial

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedOuterScaledCoefficients

open Folded FoldedCenterPreparation FoldedOuterMeridian SharpContinuation
open FoldedAxialRadiusDerivatives SignedFocalAreaRadial

private theorem clock_bounds {dim : ℕ} {cut time : ℝ} (positive : 0 < parameter dim)
    (cutPos : 0 < cut) (inside : time ∈ logZone dim cut) :
    Real.exp time ≤ √(parameter dim) / cut ∧
      timeRate (parameter dim) time * Real.exp time ≤ √(parameter dim) / cut := by
  let radius := Real.exp time
  let param := parameter dim
  have radialPos : 0 < radius := Real.exp_pos _
  have speedPos := speed_pos positive radius
  have zone : cut < √(param / (param + Real.exp (2 * time))) := inside
  rw [two_mul, Real.exp_add, ← sq, add_comm param, Real.sqrt_div positive.le] at zone
  change cut < √param / speed param radius at zone
  have upper : speed param radius ≤ √param / cut := by
    apply (le_div_iff₀ cutPos).mpr
    simpa only [mul_comm] using ((lt_div_iff₀ speedPos).mp zone).le
  have clock : timeRate param time = speed param radius / radius := by
    simpa only [radius, Real.log_exp] using rate_at_log positive radialPos
  refine ⟨le_trans ?_ upper, ?_⟩
  · change radius ≤ √(radius ^ 2 + param)
    exact (Real.sqrt_sq radialPos.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right positive.le))
  · change timeRate param time * radius ≤ _
    rwa [clock, div_mul_cancel₀ _ radialPos.ne']

private theorem radial_derivative {physical points : Field (Vec 3)} (time label : ℝ)
    (regular : ContDiffAt ℝ ∞ (uncurry physical) (Real.exp time, label))
    (rep : ∀ arg, physical (Real.exp arg) = points arg) :
    derivAxis 0 points time label = Real.exp time • derivAxis 0 physical (Real.exp time) label := by
  have smooth : DifferentiableAt ℝ (fun arg => physical arg label) (Real.exp time) :=
    (regular.differentiableAt (by simp)).comp (f := fun arg : ℝ => (arg, label)) (Real.exp time)
      (differentiableAt_id.prodMk (differentiableAt_const label))
  have chain := (smooth.hasDerivAt.scomp_of_eq time (Real.hasDerivAt_exp time) rfl).deriv
  change deriv (fun arg => points arg label) time = Real.exp time • deriv (fun arg => physical arg label) (Real.exp time)
  simpa only [comp_def, rep] using chain

theorem bounds {moving : MovingData} {dim : ℕ} (large : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {cut : ℝ} (cutPos : 0 < cut) :
    ∃ bound > (0 : ℝ), ∀ time ∈ logZone dim cut, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      let slice := measureSlice (sectionSlice (roundSection moving rows)) (parameter dim) time label
      timeRate (parameter dim) time * Real.exp time ≤ bound ∧
        |slice.drift| ≤ bound ∧ |slice.length⁻¹| ≤ bound := by
  let param := parameter dim
  have positive : 0 < param := parameter_pos (by omega : 1 < dim)
  let upper := √param / cut
  have upperPos : 0 < upper := div_pos (Real.sqrt_pos.mpr positive) cutPos
  let rectangle := Icc (0 : ℝ) upper ×ˢ Icc (0 : ℝ) (Real.pi / 6)
  have compact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  let physical := radiusSlice moving rows
  obtain ⟨partialBound, radial⟩ := compact.exists_bound_of_continuousOn
    (f := uncurry (derivAxis 0 physical)) (fun site _ =>
      (FoldedRoundSectionRegularity.partial_smooth (radiusSlice_smooth tube rows cap buffer site) 0).continuousAt.continuousWithinAt)
  let velBound := upper * max 0 partialBound
  have velNonneg : 0 ≤ velBound := mul_nonneg upperPos.le (le_max_left ..)
  obtain ⟨lower, lowerPos, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  let bound := max upper (max (velBound / lower) lower⁻¹)
  refine ⟨bound, upperPos.trans_le (le_max_left ..), ?_⟩
  intro time inTime label inLabel
  have ⟨radiusLe, clockLe⟩ := clock_bounds positive cutPos inTime
  have inRect : (Real.exp time, label) ∈ rectangle :=
    ⟨⟨(Real.exp_pos time).le, radiusLe⟩, Ioo_subset_Icc_self inLabel⟩
  let points := sectionSlice (roundSection moving rows)
  let along := derivAxis 1 points time label
  let velocity := timeRate param time • derivAxis 0 points time label
  have signedLabel : label ∈ labels := ⟨by linarith [inLabel.1, Real.pi_pos], inLabel.2.le⟩
  have lengthLe : lower ≤ ‖along‖ := by
    simpa [along, points, derivAxis, parallelSlice] using (stretch time label 0 signedLabel (by norm_num)).1
  have lengthPos := lowerPos.trans_le lengthLe
  have velLe : ‖velocity‖ ≤ velBound := by
    change ‖timeRate param time • derivAxis 0 (sectionSlice (roundSection moving rows)) time label‖ ≤ _
    have rateNonneg : 0 ≤ timeRate param time := Real.sqrt_nonneg _
    rw [radial_derivative time label (radiusSlice_smooth tube rows cap buffer _) (radiusSlice_exp moving rows),
      smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg rateNonneg (Real.exp_pos time).le)]
    exact mul_le_mul clockLe ((radial _ inRect).trans (le_max_right ..)) (norm_nonneg _) upperPos.le
  have driftLe : |⟪velocity, along⟫_ℝ / ‖along‖ ^ 2| ≤ velBound / lower := calc
    _ = |⟪velocity, along⟫_ℝ| / ‖along‖ ^ 2 := by rw [abs_div, abs_of_nonneg (sq_nonneg ‖along‖)]
    _ ≤ (‖velocity‖ * ‖along‖) / ‖along‖ ^ 2 := by gcongr; exact abs_real_inner_le_norm ..
    _ = ‖velocity‖ / ‖along‖ := by field_simp [lengthPos.ne']
    _ ≤ velBound / lower := div_le_div₀ velNonneg velLe lowerPos lengthLe
  have invLe : |‖along‖⁻¹| ≤ lower⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_anti₀ lowerPos lengthLe
  exact ⟨clockLe.trans (le_max_left ..), driftLe.trans ((le_max_left ..).trans (le_max_right ..)),
    invLe.trans ((le_max_right ..).trans (le_max_right ..))⟩

end Cartan.FoldedOuterScaledCoefficients
