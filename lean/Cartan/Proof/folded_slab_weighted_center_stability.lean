import Cartan.Spec.folded_slab_weighted_center_stability
import Cartan.Lib.FoldedSlabTraceExtension
import Cartan.Lib.FoldedSlabSpeedChart

noncomputable section

open Set Filter Function Topology

namespace Cartan.Proof

open Folded FoldedSquareTube FoldedCenterPreparation FoldedRowBanachParameter SquarePerturbedInverseChart
open FoldedSlabSourceChart FoldedSlabFittedFrame FoldedSlabTraceCoordinates FoldedSlabTraceExtension
open FoldedBarrierRawEuler (wall)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

private def targetAxis (time : ℝ) := √(FoldedSlice.targetLevel time)

private theorem targetAxis_sq (time : ℝ) : targetAxis time ^ 2 = FoldedSlice.targetLevel time :=
  Real.sq_sqrt (FoldedSlice.targetLevel_mem time).1.le

private theorem targetAxis_inside (time : ℝ) : targetAxis time ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr (FoldedSlice.targetLevel_mem _).1, by nlinarith [targetAxis_sq time, (FoldedSlice.targetLevel_mem time).2, sq_nonneg (targetAxis time-1)]⟩

private theorem weighted_at (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (time label : ℝ) :
    weightedCenter dim param sectionMap time label = √(1+(measureSlice (sectionSlice sectionMap) param time label).speed^2) *
      radiusTrace dim param sectionMap (targetAxis time) label := by
  have angle : latitude sectionMap (targetAxis time) label = sectionBeta sectionMap time label := by
    unfold latitude
    rw [targetAxis_sq]
    rfl
  simp only [radiusTrace,angle,weightedCenter,mul_assoc]

private theorem weighted_germ {data : MovingData} {param eps : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (reference data param)) (chart : FittedChart data param) (dim : ℕ) (positive : 0 < eps)
    {site : Site} (label : site.2 ∈ Icc (0 : ℝ) wall) :
    ∀ᶠ arg : Args in 𝓝 (0,site), Allowed data param arg.1 → arg.2.2 ∈ Ioo 0 wall →
      |weightedCenter dim param (modelSection data param arg.1) arg.2.1 arg.2.2 -
        weightedCenter dim param (reference data param) arg.2.1 arg.2.2| ≤ eps := by
  let origin : Args := (0,site)
  let lift := fun arg : Args => (arg.1,targetAxis arg.2.1,arg.2.2)
  have lc : ContinuousAt lift origin := by dsimp [lift,targetAxis,FoldedSlice.targetLevel]; fun_prop (disch := positivity)
  obtain ⟨trace,tc,te⟩ := trace_chart hp tube desc chart dim (site := (targetAxis site.1,site.2)) (targetAxis_inside _) label
  obtain ⟨weight,wc,we⟩ := FoldedSlabSpeedChart.weight_chart hp.le tube desc chart (FoldedBarrierFittedRegularity.chamber_mem label)
  let value := fun arg : Args => weight arg * trace (lift arg)
  have vc : ContinuousAt value origin := wc.mul (tc.comp (f := lift) lc)
  have eqns : ∀ᶠ arg : Args in 𝓝 origin, Allowed data param arg.1 → arg.2.2 ∈ Ioo 0 wall →
      value arg = weightedCenter dim param (modelSection data param arg.1) arg.2.1 arg.2.2 := by
    filter_upwards [we,lc.tendsto te] with arg hw ht allowed valid
    exact (congrArg₂ (· * ·) (hw allowed) (ht allowed.1 valid)).trans (weighted_at ..).symm
  let freeze := fun arg : Args => ((0 : Parameter),arg.2)
  have fc : ContinuousAt freeze origin := by fun_prop
  have small := (vc.sub (vc.comp (f := freeze) fc)).abs
  have close : ∀ᶠ arg : Args in 𝓝 origin, |value arg - value (freeze arg)| < eps :=
    small.eventually (gt_mem_nhds (by simpa [freeze,origin] using positive))
  filter_upwards [close,eqns,fc.tendsto eqns] with arg hc he hz allowed valid
  have ref : value (freeze arg) = weightedCenter dim param (reference data param) arg.2.1 arg.2.2 := by
    simpa only [freeze,modelSection,Section,model_zero,reference] using hz (allowed_zero desc) valid
  rw [he allowed valid,ref] at hc
  exact hc.le

theorem folded_slab_weighted_center_stability : Cartan.Spec.folded_slab_weighted_center_stability := by
  intro data dim dimension
  let param := SharpContinuation.parameter dim
  have hp : 0 < param := by
    have hd : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube _ eps positive
  obtain ⟨desc,bnd,hb,radial⟩ := folded_square_radial_stability data param tube
  have chart := folded_square_reference_chart data param tube desc
  let window : Set Site := Icc (Real.log (1/3)) (Real.log 12) ×ˢ Icc (0 : ℝ) wall
  have compact : IsCompact window := isCompact_Icc.prod isCompact_Icc
  have uniform := compact.eventually_forall_of_forall_eventually (P := fun change (site : Site) =>
    Allowed data param change → site.2 ∈ Ioo 0 wall →
      |weightedCenter dim param (modelSection data param change) site.1 site.2 -
        weightedCenter dim param (reference data param) site.1 site.2| ≤ eps)
    (fun site hs => weighted_germ hp tube desc chart dim positive hs.2)
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  let cutoff := min bnd (radius/2)
  have hc : 0 < cutoff := lt_min hb (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows data param) rows cutoff := fun band => (ready.1 band).2.2
  have smaller : SixJetClose (fittedRows data param) rows bnd := fun band order valid value hv =>
    (close band order valid value hv).trans_le (min_le_left ..)
  obtain ⟨change,normBound,reps⟩ := represents_rows hc caps close
  have secEq : modelSection data param change = roundSection data rows :=
    funext fun angle => funext fun label => SquareRoundSpatialModel.round_model_eq reps angle label
  have descent : RadialDescent (modelSection data param change) := by
    rw [secEq]
    exact radial rows caps smaller
  have allowed : Allowed data param change := ⟨descent,
    fun band value hv hcap => (reps band value hv).trans ((caps band).2 value hv hcap)⟩
  have near : dist change 0 < radius := by rw [dist_zero_right]; exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  intro time bound label valid
  have inTime : time ∈ Icc (Real.log (1/3)) (Real.log 12) := by
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) bound.1
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos time) bound.2
  have result := ball (y := change) near (time,label) ⟨inTime,Ioo_subset_Icc_self valid⟩ allowed valid
  simpa only [secEq,reference] using result

end Cartan.Proof
