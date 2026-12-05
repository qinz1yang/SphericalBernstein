import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.FoldedBoundedRadiusHeight

open Folded FoldedCenterPreparation SharpContinuation FoldedAxialRadiusDerivatives

private theorem slice_bounds (physical points : Field (Vec 3))
    (smooth : ∀ site, ContDiffAt ℝ ∞ (uncurry physical) site)
    (rep : ∀ time, physical (Real.exp time) = points time) (top : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      ‖derivAxis 0 points (Real.log radius) label‖ ≤ radius * bound ∧
      ‖derivAxis 1 points (Real.log radius) label‖ ≤ bound := by
  let box := Icc (0 : ℝ) top ×ˢ Icc (0 : ℝ) (Real.pi / 6)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have uniform (axis : Fin 2) : ∃ bound : ℝ, ∀ site ∈ box, ‖derivAxis axis physical site.1 site.2‖ ≤ bound :=
    compact.exists_bound_of_continuousOn (f := uncurry (derivAxis axis physical)) (fun site _ =>
      (FoldedRoundSectionRegularity.partial_smooth (smooth site) axis).continuousAt.continuousWithinAt)
  obtain ⟨first, radial⟩ := uniform 0
  obtain ⟨second, angular⟩ := uniform 1
  let bound := max 0 (max first second)
  have nonneg : 0 ≤ bound := le_max_left ..
  refine ⟨bound, nonneg, ?_⟩
  intro radius hr label hl
  have inside : (radius, label) ∈ box := ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hl⟩
  have back := Real.exp_log hr.1
  have diff : DifferentiableAt ℝ (fun arg => physical arg label) radius :=
    (smooth (radius, label)).differentiableAt (by simp) |>.comp (f := fun arg : ℝ => (arg, label))
      radius (differentiableAt_id.prodMk (differentiableAt_const label))
  have radialEq : derivAxis 0 points (Real.log radius) label = radius • derivAxis 0 physical radius label := by
    have chain := (diff.hasDerivAt.scomp_of_eq (Real.log radius) (Real.hasDerivAt_exp _) back.symm).deriv
    change deriv (fun arg => points arg label) _ = radius • deriv (fun arg => physical arg label) radius
    simpa only [comp_def, rep, back] using chain
  have angularEq : derivAxis 1 points (Real.log radius) label = deriv (physical radius) label := by
    change deriv (points (Real.log radius)) label = _
    rw [← rep, back]
  have radialBound : ‖derivAxis 0 points (Real.log radius) label‖ ≤ radius * bound := by
    rw [radialEq, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_left ((radial _ inside).trans ((le_max_left ..).trans (le_max_right ..))) hr.1.le
  have angularBound : ‖derivAxis 1 points (Real.log radius) label‖ ≤ bound := by
    rw [angularEq]
    exact (angular _ inside).trans ((le_max_right ..).trans (le_max_right ..))
  exact ⟨radialBound, angularBound⟩

theorem partial_bounds_on_box {data : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ}
    (jet : ClosedJet param (roundSection data rows) height) (top : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      |derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧
      |derivAxis 1 height (Real.log radius) label| ≤ bound := by
  obtain ⟨bound, nonneg, bounds⟩ := slice_bounds (radiusSlice data rows) (sectionSlice (roundSection data rows))
    (radiusSlice_smooth tube rows cap buffer) (radiusSlice_exp data rows) top
  refine ⟨1 / √param + 2 * bound, by positivity, ?_⟩
  intro radius hr label hl
  obtain ⟨radialBound, angularBound⟩ := bounds radius hr label hl
  have regular : 0 < ‖derivAxis 1 (sectionSlice (roundSection data rows)) (Real.log radius) label‖ := by
    change 0 < ‖deriv (sectionSlice (roundSection data rows) (Real.log radius)) label‖
    rw [← radiusSlice_exp, Real.exp_log hr.1, norm_pos_iff]
    exact FoldedSignedParallelCoordinates.speed_signed buffer (compactAxis_lt radius)
      (show label ∈ FoldedSquareTube.labels from ⟨by linarith [hl.1, Real.pi_pos], hl.2.le⟩)
  have both := FoldedAxialRadiusSlope.partial_bounds positive hr.1 hl jet radialBound angularBound regular
  exact ⟨both.1, both.2.trans (by linarith [show 0 ≤ 1 / √param by positivity])⟩

end Cartan.FoldedBoundedRadiusHeight
