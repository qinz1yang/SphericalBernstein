import Cartan.Spec.folded_axial_prepared_barrier_drop
import Cartan.Lib.FoldedEulerAmplitudeChart
import Cartan.Lib.FoldedAxialTrialComparison

noncomputable section

namespace Cartan.Proof

open Set Filter Topology Folded FoldedCenterPreparation FoldedSquareTube FoldedAxialTrialComparison
open FoldedSixPrimitiveParameter FoldedSixJetSliceChart FoldedEulerAmplitudeChart FoldedContactEulerGerms
open FoldedAxialBarrierContact FoldedEulerNumeratorRegularity SquarePerturbedCapLevels

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private abbrev axialTrace (field : Field (Vec 3)) (param time label : ℝ) := traceAt field param axialShape time label

private theorem uniform_axial_derivative {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param) :
    ∀ᶠ change : Parameter in 𝓝 0, RadialDescent (Section data param change) → ∀ time label,
      FoldedSlice.targetLevel time ∈ middleLevels data param → regular time label → ∀ amp ∈ window,
      DerivativeClose (axialTrace (points data param change) param time label) (axialTrace (angularSlice data param) param time label) amp := by
  let middle := middleLevels data param
  let logTime := FoldedHessianMeridianUniform.logTime
  let times := (logTime '' middle) ∩ {time : ℝ | Real.exp time ≤ 3/8}
  let region := window ×ˢ (times ×ˢ Icc (0:ℝ) (Real.pi/6))
  have logCont : ContinuousOn logTime middle := by
    intro square hs
    obtain ⟨lo,hi⟩ := levels_interior desc hs
    apply ContinuousAt.continuousWithinAt
    unfold logTime FoldedHessianMeridianUniform.logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero lo.ne' (sub_ne_zero.mpr hi.ne'))
  have middleCompact : IsCompact times := ((compact_levels tube).image_of_continuousOn logCont).inter_right (isClosed_le Real.continuous_exp continuous_const)
  have compact : IsCompact region := isCompact_Icc.prod (middleCompact.prod isCompact_Icc)
  let claim := fun (change : Parameter) (pos : ℝ × ℝ × ℝ) => RadialDescent (Section data param change) →
    pos.2.2 ∈ Ioo 0 (Real.pi/6) → DerivativeClose (axialTrace (points data param change) param pos.2.1 pos.2.2)
      (axialTrace (angularSlice data param) param pos.2.1 pos.2.2) pos.1
  have uniform := compact.eventually_forall_of_forall_eventually (x₀ := (0:Parameter)) (P := claim) (by
    intro pos member
    have small : |pos.1| ≤ limit := abs_le.mpr member.1
    have bound := mul_le_mul small (shape_bound member.2.1.2) (abs_nonneg _) (by norm_num [limit])
    have height : pos.1 * axialShape pos.2.1 ∈ heights := by
      apply abs_le.mp; rw [abs_mul]; exact bound.trans (by norm_num [limit])
    obtain ⟨value,cont,localDeriv⟩ := FoldedEulerAmplitudeChart.local_chart hp tube desc chart member.2.2 shape_regular height
    let eval := fun arg : Parameter × (ℝ × ℝ × ℝ) => pack arg.1 arg.2.1 arg.2.2.1 arg.2.2.2
    let fitted := fun arg : Parameter × (ℝ × ℝ × ℝ) => pack 0 arg.2.1 arg.2.2.1 arg.2.2.2
    let base : Parameter × (ℝ × ℝ × ℝ) := (0,pos)
    have ec : ContinuousAt eval base := by dsimp only [eval,pack]; fun_prop
    have fc : ContinuousAt fitted base := by dsimp only [fitted,pack]; fun_prop
    have diff := ((cont.comp (f := eval) ec).sub (cont.comp (f := fitted) fc)).abs
    have same : |value (eval base) - value (fitted base)| < 1/4 := by simp [eval,fitted,base]
    have close := diff.eventually_lt continuousAt_const same
    have zeroDesc : RadialDescent (Section data param 0) := by simpa only [Section,model_zero] using desc
    filter_upwards [ec.tendsto localDeriv,fc.tendsto localDeriv,close] with arg actual ref near
    intro allowed inside
    have hd := (actual allowed inside).sub (ref zeroDesc inside)
    refine ⟨value (eval arg) - value (fitted arg),?_,near.le⟩
    simpa only [eval,fitted,pack,zero_points,Pi.sub_def,axialTrace] using! hd)
  filter_upwards [uniform] with change all allowed time label hm inside amp ha
  apply all (amp,time,label) _ allowed inside.2
  exact ⟨ha,⟨⟨_,hm,FoldedHessianMeridianUniform.logTime_target _⟩,inside.1⟩,Ioo_subset_Icc_self inside.2⟩

theorem folded_axial_prepared_barrier_drop : Cartan.Spec.folded_axial_prepared_barrier_drop := by
  intro moving dim hd param tube cylinder
  have hd' : (8:ℝ) ≤ dim := by exact_mod_cast hd
  have hp : 0 < param := by dsimp [param,SharpContinuation.parameter]; exact div_pos (by norm_num) (by linarith)
  obtain ⟨desc,bound,hb,radial⟩ := folded_square_radial_stability moving param tube
  have chart := folded_square_reference_chart moving param tube desc
  obtain ⟨radius,hr,near⟩ := Metric.eventually_nhds_iff.mp (uniform_axial_derivative hp tube desc chart)
  let cutoff := min bound (radius/2)
  have hc : 0 < cutoff := lt_min hb (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready
  dsimp only
  intro time label inside amp small
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have actual := radial rows caps (fun band order ho value hv => (close band order ho value hv).trans_le (min_le_left ..))
  let pts := sectionSlice (roundSection moving rows)
  have zeroTrial : radialTrial axialShape 0 = (0 : Field ℝ) := by funext xx zz; simp [radialTrial]
  change amp * (contactTrace pts param (radialTrial axialShape amp) time label - contactTrace pts param 0 time label) ≤ _
  rw [← zeroTrial]
  have fitted := fitted_drop cylinder inside small
  by_cases middle : FoldedSlice.targetLevel time ∈ middleLevels moving param
  · obtain ⟨change,size,reps⟩ := represents_rows hc caps close
    have eqn : Section moving param change = roundSection moving rows := by
      funext beta label
      apply SquareRoundSpatialModel.round_congr
      intro band
      exact reps band _ (SquareRoundSpatialModel.native_mem (FoldedSlice.square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)))
    have nearChange : dist change 0 < radius := by rw [dist_zero_right]; exact size.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
    have allowed : RadialDescent (Section moving param change) := eqn.symm ▸ actual
    have compare := near nearChange allowed time label middle inside
    apply signed_transfer (actual := axialTrace pts param time label) (reference := axialTrace (angularSlice moving param) param time label)
      _ (abs_le.mp small) fitted
    simpa only [points,eqn,pts] using compare
  · have equal := cap_germ (site := (time,label)) tube desc actual caps middle
    have cosNe : Real.cos (3*label) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.2.1,Real.pi_pos],by linarith [inside.2.2]⟩).ne'
    have eqn (scale : ℝ) : contactTrace pts param (radialTrial axialShape scale) time label =
        contactTrace (angularSlice moving param) param (radialTrial axialShape scale) time label :=
      trace_germ (site := (time,label)) (left := pts) (right := angularSlice moving param) param (radialTrial axialShape scale) equal cosNe
    rw [eqn amp,eqn 0]
    linarith only [fitted,sq_nonneg amp]

end Cartan.Proof
