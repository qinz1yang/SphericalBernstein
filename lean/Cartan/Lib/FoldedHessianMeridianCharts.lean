import Cartan.Lib.FoldedHessianMeridianComparison
import Cartan.Lib.SquarePerturbedCapLevels

noncomputable section

set_option maxHeartbeats 2000000

namespace Cartan.FoldedHessianMeridianCharts

open Set Filter Topology Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquarePerturbedInverseChart SquarePerturbedCapLevels FoldedHessianMeridianJet FoldedHessianMeridianComparison
open scoped InnerProductSpace

abbrev chartPoints (data : MovingData) (param : ℝ) (change : Parameter) := sectionSlice (Section data param change)

theorem at_log (sectionMap : Field (Vec 4)) (time label : ℝ) :
    sectionSlice sectionMap time label = sliceAtSquare sectionMap (FoldedSlice.targetLevel time) label := rfl

theorem zero_points (data : MovingData) (param : ℝ) : chartPoints data param 0 = angularSlice data param := by
  simp only [chartPoints,Section,model_zero,FoldedFittedCenterHessian.fitted_slice]

theorem fitted_unit (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (site : Site) :
    ‖angularSlice data param site.1 site.2‖ = 1 := by
  rw [← FittedSquareLevels.fitted_at_log]
  exact FittedSquareLevels.fitted_unit tube ⟨(FoldedSlice.targetLevel_mem _).1.le,(FoldedSlice.targetLevel_mem _).2⟩ _

theorem fitted_length {data : MovingData} {param : ℝ} (chart : FittedChart data param) {site : Site}
    (hl : site.2 ∈ labels) : 0 < entries (angularSlice data param) param site 0 := by
  change 0 < ‖deriv (angularSlice data param site.1) site.2‖
  rw [← FittedSquareLevels.fitted_at_log]
  exact norm_pos_iff.mpr (chart.immersed _ ⟨(FoldedSlice.targetLevel_mem _).1.le,(FoldedSlice.targetLevel_mem _).2⟩ _ hl)

private theorem normalized_unit {vec : Vec 3} (hn : direction vec ≠ 0) : ‖direction vec‖ = 1 := by
  have nz : vec ≠ 0 := fun h => hn (by rw [h]; simp [direction])
  simp [direction,norm_smul,norm_ne_zero_iff.mpr nz]

theorem local_good {data : MovingData} {param eps : ℝ} (hp : 0 ≤ param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (he : 0 < eps) {site : Site} (hl : site.2 ∈ labels) :
    ∀ᶠ arg : Parameter × Site in 𝓝 (0,site), Allowed data param arg.1 →
      Good (angularSlice data param) (chartPoints data param arg.1) param eps arg.2 := by
  let origin : Parameter × Site := (0,site)
  let lift := fun arg : Parameter × Site => ((arg.1,FoldedSlice.targetLevel arg.2.1),arg.2.2)
  have liftSmooth : ContDiffAt ℝ 2 lift origin := by dsimp [lift,FoldedSlice.targetLevel]; fun_prop (disch := positivity)
  obtain ⟨curve,cs,agree⟩ := interior_chart tube desc chart (FoldedSlice.targetLevel_mem site.1) hl
  let field := curve ∘ lift
  have smooth : ContDiffAt ℝ 2 field origin := cs.comp origin liftSmooth
  have chartEq : ∀ᶠ arg : Parameter × Site in 𝓝 origin, Allowed data param arg.1 → field arg = chartPoints data param arg.1 arg.2.1 arg.2.2 := by
    filter_upwards [liftSmooth.continuousAt.tendsto agree] with arg h allowed
    change curve (lift arg) = sectionSlice (Section data param arg.1) arg.2.1 arg.2.2
    rw [at_log]
    exact h allowed
  have germs : ∀ᶠ arg : Parameter × Site in 𝓝 origin, Allowed data param arg.1 →
      Function.uncurry (fiberField field arg.1) =ᶠ[𝓝 arg.2] Function.uncurry (chartPoints data param arg.1) := by
    filter_upwards [eventually_eventually_nhds.mpr chartEq] with arg hm allowed
    have incl : ContinuousAt (fun pos : Site => (arg.1,pos)) arg.2 := by fun_prop
    filter_upwards [incl.tendsto hm] with pos hm using hm allowed
  have zg := (germs.self_of_nhds (allowed_zero desc))
  change Function.uncurry (fiberField field 0) =ᶠ[𝓝 site] Function.uncurry (chartPoints data param 0) at zg
  rw [zero_points] at zg
  have tangentEq := (axis_germ zg 1).eq_of_nhds
  have unit : ‖field origin‖ = 1 := (congrArg norm zg.eq_of_nhds).trans (fitted_unit data tube site)
  have pos := fitted_length chart hl
  have lengthPos : 0 < ‖derivAxis 1 (fiberField field 0) site.1 site.2‖ :=
    (congrArg norm tangentEq).symm ▸ pos
  have orth := FoldedContactFrameCalculus.unit_partial
    ((FoldedFittedCenterHessian.fitted_smooth tube site).differentiableAt (by decide)) (Eventually.of_forall (fitted_unit data tube)) 1
  have crossNe : crossVec (field origin) (derivAxis 1 (fiberField field 0) site.1 site.2) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [FoldedContactFrameCalculus.cross_norm unit]
    · exact lengthPos.ne'
    · change ⟪fiberField field 0 site.1 site.2,derivAxis 1 (fiberField field 0) site.1 site.2⟫_ℝ = 0
      rw [show fiberField field 0 site.1 site.2 = _ from zg.eq_of_nhds, show derivAxis 1 (fiberField field 0) site.1 site.2 = _ from tangentEq]
      exact orth
  let vals := fun arg : Parameter × Site => entries (fiberField field arg.1) param arg.2
  have cont : ContinuousAt vals origin := entries_joint hp smooth crossNe lengthPos.ne'
  let freeze := fun arg : Parameter × Site => ((0 : Parameter),arg.2)
  have freezeCont : ContinuousAt freeze origin := by fun_prop
  have refPos : 0 < vals origin 0 := lengthPos
  have refCont : ContinuousAt (vals ∘ freeze) origin := ContinuousAt.comp (g := vals) (f := freeze)
    (show ContinuousAt vals (freeze origin) from cont) freezeCont
  have diffSmall : ∀ᶠ arg in 𝓝 origin, ‖errors (vals (freeze arg)) (vals arg)‖ < eps :=
    small_errors (before := vals ∘ freeze) (after := vals) he refCont cont rfl refPos
  have lengths : ∀ᶠ arg in 𝓝 origin, 0 < vals arg 0 := continuousAt_const.eventually_lt
    (continuousAt_pi.mp cont 0) refPos
  have nonzero := smooth.continuousAt.eventually_ne (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
  filter_upwards [germs,freezeCont.tendsto germs,diffSmall,lengths,nonzero,smooth.eventually (by decide)] with arg ha hr small len nz diff allowed
  have act := ha allowed
  have ref := hr (allowed_zero desc)
  change Function.uncurry (fiberField field 0) =ᶠ[𝓝 arg.2] Function.uncurry (chartPoints data param 0) at ref
  rw [zero_points] at ref
  have actEntries := (entries_germ param act).eq_of_nhds
  have refEntries := (entries_germ param ref).eq_of_nhds
  have incl : ContDiffAt ℝ 2 (fun pos : Site => (arg.1,pos)) arg.2 := by fun_prop
  have hpnt : field arg = chartPoints data param arg.1 arg.2.1 arg.2.2 := act.eq_of_nhds
  have actualNe : chartPoints data param arg.1 arg.2.1 arg.2.2 ≠ 0 := hpnt ▸ nz
  refine ⟨(diff.comp arg.2 incl).congr_of_eventuallyEq act.symm, ?_, ?_, ?_⟩
  · exact normalized_unit actualNe
  · exact actEntries ▸ len
  · intro index
    rw [← actEntries, ← refEntries]
    exact (norm_le_pi_norm (errors (vals (freeze arg)) (vals arg)) index).trans small.le

end Cartan.FoldedHessianMeridianCharts
