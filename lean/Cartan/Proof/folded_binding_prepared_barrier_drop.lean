import Cartan.Spec.folded_binding_prepared_barrier_drop
import Cartan.Lib.FoldedBarrierLocalAmplitude

noncomputable section

namespace Cartan.Proof

open Set Filter Topology Folded FoldedSquareTube FoldedCenterPreparation FoldedBarrierRawEuler
open FoldedBindingBarrierCapTransfer FoldedSixJetRowChart FoldedSixJetInverseChart FoldedBarrierLocalAmplitude
open SquarePerturbedCapLevels FoldedHessianMeridianUniform

private def amplitudeError (moving : MovingData) (param : ℝ) (change : Parameter) (place : Place) :=
  traceAt (points moving param change) param place.1.1 place.2 - traceAt (angularSlice moving param) param place.1.1 place.2

private theorem local_error {moving : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube moving param)
    (desc : RadialDescent (roundSection moving (fittedRows moving param))) (chart : FittedChart moving param)
    (cylinder : CylinderBounds moving param) {place : Place} (hl : place.2 ∈ Icc (0 : ℝ) wall) (ha : |place.1.2| ≤ 1 / 2 ^ 20) :
    ∀ᶠ p : Parameter × Place in 𝓝 (0,place), RadialDescent (sectionAt moving param p.1) → p.2.2 ∈ Ioo 0 wall →
      DifferentiableAt ℝ (amplitudeError moving param p.1 p.2) p.2.1.2 ∧ |deriv (amplitudeError moving param p.1 p.2) p.2.1.2| ≤ 1 / 4 := by
  obtain ⟨coeff, cont, near⟩ := local_model positive tube desc chart cylinder hl ha
  let freeze := fun p : Parameter × Place => ((0 : Parameter),p.2)
  have fc : ContinuousAt freeze (0,place) := by dsimp [freeze]; fun_prop
  have fixed : ContinuousAt (coeff ∘ freeze) (0,place) := cont.comp (f := freeze) fc
  have close := (cont.sub fixed).abs.eventually_lt continuousAt_const
    (show |coeff (0,place) - coeff (freeze (0,place))| < 1 / 4 by simp [freeze])
  filter_upwards [near, fc.tendsto near, close] with p actual original small descent inside
  have ref := original (show RadialDescent (sectionAt moving param 0) by simpa only [sectionAt, rowsAt_zero] using desc) inside
  change HasDerivAt (traceAt (points moving param 0) param p.2.1.1 p.2.2) (coeff (freeze p)) p.2.1.2 at ref
  rw [points_zero] at ref
  have hd := (actual descent inside).sub ref
  exact ⟨hd.differentiableAt, hd.deriv ▸ small.le⟩

set_option maxHeartbeats 1000000 in
theorem folded_binding_prepared_barrier_drop : Cartan.Spec.folded_binding_prepared_barrier_drop := by
  apply of_middle_error
  intro moving dim hd
  dsimp only
  intro tube cylinder
  let param := SharpContinuation.parameter dim
  have positive : 0 < param := by
    have hdim : (8 : ℝ) ≤ dim := by exact_mod_cast hd
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  obtain ⟨desc,bound,hb,radial⟩ := folded_square_radial_stability moving param tube
  have chart := folded_square_reference_chart moving param tube desc
  let mid := middleLevels moving param
  have comp := compact_levels tube
  have logCont : ContinuousOn logTime mid := by
    intro square hs
    obtain ⟨hs₀,hs₁⟩ := levels_interior desc hs
    apply ContinuousAt.continuousWithinAt
    unfold logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero hs₀.ne' (sub_ne_zero.mpr hs₁.ne'))
  let lim : ℝ := 1 / 2 ^ 20
  let region : Set Place := ((logTime '' mid) ×ˢ Icc (-lim) lim) ×ˢ Icc 0 wall
  have compact : IsCompact region := ((comp.image_of_continuousOn logCont).prod isCompact_Icc).prod isCompact_Icc
  have near := compact.eventually_forall_of_forall_eventually (P := fun (change : Parameter) (place : Place) =>
    RadialDescent (sectionAt moving param change) → place.2 ∈ Ioo 0 wall →
      DifferentiableAt ℝ (amplitudeError moving param change place) place.1.2 ∧ |deriv (amplitudeError moving param change place) place.1.2| ≤ 1 / 4)
    (fun place hplace => local_error positive tube desc chart cylinder hplace.2 (abs_le.mpr hplace.1.2))
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp near
  let cutoff := min bound (radius/2)
  have hc : 0 < cutoff := lt_min hb (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready time label hm _ inside scale ha
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have smaller : SixJetClose (fittedRows moving param) rows bound := fun band order ho value hv =>
    (close band order ho value hv).trans_le (min_le_left ..)
  obtain ⟨change, normBound, rep⟩ := FoldedSixJetRowChart.represents_rows hc caps close
  have secEq : sectionAt moving param change = roundSection moving rows := by
    funext angle label
    exact SquareRoundSpatialModel.round_congr _ _ fun band => rep band _ (SquareRoundSpatialModel.native_mem
      (FoldedSlice.square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)))
  have inBall : dist change 0 < radius := by
    rw [dist_zero_right]; exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  have inRegion : ((time,scale),label) ∈ region :=
    ⟨⟨⟨_,hm,logTime_target _⟩,abs_le.mp ha⟩, Ioo_subset_Icc_self inside⟩
  have result := ball (y := change) inBall ((time,scale),label) inRegion (secEq.symm ▸ radial rows caps smaller) inside
  simpa only [amplitudeError, points, secEq, param] using result

end Cartan.Proof
