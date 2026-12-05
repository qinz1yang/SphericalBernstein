import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedBracketingAngular
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Function
open scoped ContDiff NNReal

set_option maxHeartbeats 1600000

namespace Cartan.FoldedGateHeightBoxes

open Folded FoldedCenterPreparation SharpContinuation FoldedAxialRadiusDerivatives

abbrev edge : ℝ := Real.pi / 6

attribute [local irreducible] roundSection sectionSlice radiusSlice

theorem uniform_partials {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (top : ℝ) :
    ∃ bound : ℝ≥0, ∀ height : Field ℝ, ClosedJet param (roundSection moving rows) height →
      ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ Ioo 0 edge,
        |derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧
        |derivAxis 1 height (Real.log radius) label| ≤ bound := by
  let physical := radiusSlice moving rows
  let points := sectionSlice (roundSection moving rows)
  let box := Icc (0 : ℝ) top ×ˢ Icc 0 edge
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have smooth := radiusSlice_smooth tube rows cap buffer
  have uniform (axis : Fin 2) : ∃ upper : ℝ, ∀ site ∈ box,
      ‖derivAxis axis physical site.1 site.2‖ ≤ upper :=
    compact.exists_bound_of_continuousOn (f := uncurry (derivAxis axis physical)) (fun site _ =>
      (FoldedRoundSectionRegularity.partial_smooth (smooth site) axis).continuousAt.continuousWithinAt)
  obtain ⟨first, radial⟩ := uniform 0
  obtain ⟨second, angular⟩ := uniform 1
  let bound := max 0 (max first second)
  have nonneg : 0 ≤ bound := le_max_left ..
  refine ⟨⟨1 / √param + 2 * bound, by positivity⟩, ?_⟩
  intro height jet radius hr label hl
  have inside : (radius, label) ∈ box := ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hl⟩
  have back := Real.exp_log hr.1
  have diff : DifferentiableAt ℝ (fun value => physical value label) radius :=
    (smooth (radius, label)).differentiableAt (by simp) |>.comp (f := fun value : ℝ => (value, label))
      radius (differentiableAt_id.prodMk (differentiableAt_const label))
  have radialEq : derivAxis 0 points (Real.log radius) label = radius • derivAxis 0 physical radius label := by
    have chain := (diff.hasDerivAt.scomp_of_eq (Real.log radius) (Real.hasDerivAt_exp _) back.symm).deriv
    change deriv (fun value => points value label) _ = radius • deriv (fun value => physical value label) radius
    simpa only [comp_def, physical, points, radiusSlice_exp, back] using chain
  have angularEq : derivAxis 1 points (Real.log radius) label = derivAxis 1 physical radius label := by
    change deriv (points (Real.log radius)) label = deriv (physical radius) label
    rw [show points (Real.log radius) = physical radius by dsimp only [points, physical]; rw [← radiusSlice_exp, back]]
  have radialBound : ‖derivAxis 0 points (Real.log radius) label‖ ≤ radius * bound := by
    rw [radialEq, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_left ((radial _ inside).trans ((le_max_left ..).trans (le_max_right ..))) hr.1.le
  have angularBound : ‖derivAxis 1 points (Real.log radius) label‖ ≤ bound := by
    rw [angularEq]
    exact (angular _ inside).trans ((le_max_right ..).trans (le_max_right ..))
  have edgePos : 0 < edge := by unfold edge; positivity
  have labelValid : label ∈ labels := ⟨(neg_nonpos.mpr edgePos.le).trans hl.1.le, hl.2.le⟩
  have regular : 0 < ‖derivAxis 1 points (Real.log radius) label‖ :=
    norm_pos_iff.mpr (FoldedEndpointAngularFrame.log_immersed buffer (Real.log radius) labelValid)
  have both := FoldedAxialRadiusSlope.partial_bounds positive hr.1 hl jet radialBound angularBound regular
  exact ⟨both.1, both.2.trans (by change bound ≤ 1 / √param + 2 * bound; linarith [show 0 ≤ 1 / √param by positivity])⟩

theorem positive_lipschitz {height : Field ℝ} (smooth : ChamberSmooth height) {top : ℝ} {bound : ℝ≥0}
    (bounds : ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ Ioo 0 edge,
      |derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧
      |derivAxis 1 height (Real.log radius) label| ≤ bound) :
    LipschitzOnWith (bound + bound) (fun site : ℝ × ℝ => height (Real.log site.1) site.2)
      (Ioo 0 top ×ˢ Ioo 0 edge) := by
  have radial {label : ℝ} (hl : label ∈ Ioo 0 edge) :
      LipschitzOnWith bound (fun radius => height (Real.log radius) label) (Ioo 0 top) := by
    apply (convex_Ioo (0 : ℝ) top).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun radius => derivAxis 0 height (Real.log radius) label / radius)
    · intro radius hr
      have timeDeriv : HasDerivAt (fun time => height time label) (derivAxis 0 height (Real.log radius) label) (Real.log radius) :=
        ((FoldedBracketingAngular.height_at smooth (Real.log radius) hl).comp
          (f := fun time : ℝ => (time, label)) (Real.log radius)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
      simpa only [comp_def, div_eq_mul_inv] using
        (timeDeriv.comp radius (Real.hasDerivAt_log hr.1.ne')).hasDerivWithinAt (s := Ioo 0 top)
    · exact fun radius hr => (bounds radius hr label hl).1
  have angular {radius : ℝ} (hr : radius ∈ Ioo (0 : ℝ) top) :
      LipschitzOnWith bound (height (Real.log radius)) (Ioo 0 edge) := by
    apply (convex_Ioo (0 : ℝ) edge).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := derivAxis 1 height (Real.log radius))
    · exact fun label hl => (FoldedBracketingAngular.height_deriv smooth (Real.log radius) hl).hasDerivWithinAt
    · exact fun label hl => (bounds radius hr label hl).2
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  rintro ⟨radius, label⟩ first ⟨other, angle⟩ second
  calc
    _ ≤ dist (height (Real.log radius) label) (height (Real.log other) label) +
        dist (height (Real.log other) label) (height (Real.log other) angle) := dist_triangle ..
    _ ≤ (bound : ℝ) * dist radius other + bound * dist label angle :=
      add_le_add ((radial first.2).dist_le_mul _ first.1 _ second.1)
        ((angular second.1).dist_le_mul _ first.2 _ second.2)
    _ ≤ _ := by
      rw [NNReal.coe_add, add_mul, Prod.dist_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) bound.2)
        (mul_le_mul_of_nonneg_left (le_max_right ..) bound.2)

end Cartan.FoldedGateHeightBoxes
