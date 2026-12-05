import Cartan.Lib.FoldedSlabSourceChart
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Set Filter Function Topology

set_option maxHeartbeats 1200000

namespace Cartan.FoldedSlabSpeedChart

open Folded FoldedSquareTube FoldedRowBanachParameter SquarePerturbedInverseChart
open FoldedHessianMeridianCharts FoldedHessianMeridianJet FoldedSlabSourceChart

theorem weight_chart {data : MovingData} {param : ℝ} (hp : 0 ≤ param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    {site : FoldedSlabSourceChart.Site} (label : site.2 ∈ labels) :
    ∃ weight : Args → ℝ, ContinuousAt weight (0,site) ∧ ∀ᶠ arg : Args in 𝓝 (0,site), Allowed data param arg.1 →
      weight arg = √(1 + (measureSlice (sectionSlice (modelSection data param arg.1)) param arg.2.1 arg.2.2).speed ^ 2) := by
  let origin : Args := (0,site)
  let lift := fun arg : Args => ((arg.1,FoldedSlice.targetLevel arg.2.1),arg.2.2)
  have hs : ContDiffAt ℝ 2 lift origin := by dsimp [lift,FoldedSlice.targetLevel]; fun_prop (disch := positivity)
  obtain ⟨curve,cs,agree⟩ := interior_chart tube desc chart (FoldedSlice.targetLevel_mem site.1) label
  let field := curve ∘ lift
  have smooth : ContDiffAt ℝ 2 field origin := cs.comp origin hs
  have eqns : ∀ᶠ arg : Args in 𝓝 origin, Allowed data param arg.1 → field arg = chartPoints data param arg.1 arg.2.1 arg.2.2 := by
    filter_upwards [hs.continuousAt.tendsto agree] with arg hx ha
    change curve (lift arg) = sectionSlice (Section data param arg.1) arg.2.1 arg.2.2
    rw [at_log]
    exact hx ha
  have germs : ∀ᶠ arg : Args in 𝓝 origin, Allowed data param arg.1 →
      uncurry (fiberField field arg.1) =ᶠ[𝓝 arg.2] uncurry (chartPoints data param arg.1) := by
    filter_upwards [eventually_eventually_nhds.mpr eqns] with arg hx ha
    have inc : ContinuousAt (fun pos : FoldedSlabSourceChart.Site => (arg.1,pos)) arg.2 := by fun_prop
    filter_upwards [inc.tendsto hx] with pos hpos using hpos ha
  have ref := germs.self_of_nhds (allowed_zero desc)
  change uncurry (fiberField field 0) =ᶠ[𝓝 site] uncurry (chartPoints data param 0) at ref
  rw [zero_points] at ref
  have pt : field origin = angularSlice data param site.1 site.2 := ref.eq_of_nhds
  have vel : derivAxis 1 (fiberField field 0) site.1 site.2 = derivAxis 1 (angularSlice data param) site.1 site.2 := (axis_germ ref 1).eq_of_nhds
  have nz := FoldedBarrierFittedRegularity.cross_ne tube chart site.1 label
  have length := fitted_length (site := site) chart label
  have crossNe : crossVec (field origin) (derivAxis 1 (fiberField field 0) site.1 site.2) ≠ 0 := by rwa [pt,vel]
  have lengthNe : ‖derivAxis 1 (fiberField field 0) site.1 site.2‖ ≠ 0 := by rw [vel]; exact length.ne'
  let speed := fun arg : Args => entries (fiberField field arg.1) param arg.2 2
  have cont : ContinuousAt speed origin := continuousAt_pi.mp (entries_joint hp smooth crossNe lengthNe) 2
  refine ⟨fun arg => √(1 + speed arg ^ 2), (continuousAt_const.add (cont.pow 2)).sqrt, ?_⟩
  filter_upwards [germs] with arg harg allowed
  have eqn := congrFun ((entries_germ param (harg allowed)).eq_of_nhds) 2
  exact congrArg (fun val : ℝ => √(1 + val ^ 2)) eqn

end Cartan.FoldedSlabSpeedChart
