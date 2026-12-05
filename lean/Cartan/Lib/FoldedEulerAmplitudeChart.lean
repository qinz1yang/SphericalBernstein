import Cartan.Lib.FoldedSixJetSliceChart
import Cartan.Lib.FoldedEulerNumeratorRegularity
import Cartan.Lib.FoldedContactWallParity
import Cartan.Lib.FoldedEulerWallDivision
import Cartan.Lib.SquareStripUniformEstimate
import Cartan.Proof.folded_square_parallel_chord
import Cartan.Proof.folded_square_buffer_transfer
import Cartan.Lib.CylinderTailWeight

noncomputable section

namespace Cartan.FoldedEulerAmplitudeChart

open Set Filter Topology Folded FoldedSquareTube FoldedHessianMeridianJet FoldedContactEulerGerms
open FoldedEulerNumeratorRegularity FoldedSixPrimitiveParameter FoldedSixJetSliceChart FoldedContactWallParity
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Args := ((Parameter × ℝ) × ℝ) × ℝ
abbrev pack (change : Parameter) (amp time label : ℝ) : Args := (((change,amp),time),label)
abbrev position (arg : Args) : Point Parameter := (arg.1.1,arg.1.2,arg.2)
abbrev geometry (arg : Args) : Parameter × (ℝ × ℝ) := (arg.1.1.1,arg.1.2,arg.2)

def traceAt (points : Field (Vec 3)) (param : ℝ) (shape : ℝ → ℝ) (time label amp : ℝ) :=
  contactTrace points param (radialTrial shape amp) time label

private theorem parallel_congr_at {left right : Field (Vec 3)} {first second : ℝ}
    (same : left first = right second) (height : ℝ) :
    (fun angle => parallelSlice left first angle height) = (fun angle => parallelSlice right second angle height) := by
  funext angle
  simp only [parallelSlice,sliceNormal,derivAxis,show (1 : Fin 2) ≠ 0 by decide,ite_false,same]

private theorem label_diff {pts : Field (Vec 3)} {square label height : ℝ}
    (hd : DifferentiableAt ℝ (strip pts square) (label,height)) :
    DifferentiableAt ℝ (fun angle => parallelSlice pts square angle height) label :=
  hd.comp (f := fun angle : ℝ => (angle,height)) label (by fun_prop)

private theorem fitted_parallel_ne {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (chart : FittedChart data param) (time : ℝ) {label height : ℝ} (hl : label ∈ labels) (hh : height ∈ heights) :
    deriv (fun angle => parallelSlice (angularSlice data param) time angle height) label ≠ 0 := by
  let square := FoldedSlice.targetLevel time
  have sq : square ∈ Ico (0 : ℝ) 1 := ⟨(FoldedSlice.targetLevel_mem _).1.le,(FoldedSlice.targetLevel_mem _).2⟩
  obtain ⟨lower,hpos,lowerBound⟩ := Proof.folded_square_parallel_chord data param tube chart
  have diff : DifferentiableAt ℝ (fun angle => parallelSlice (fittedPoints data param) square angle height) label :=
    label_diff (pts := fittedPoints data param) (square := square) (SquareStripUniformEstimate.fitted_differentiable (square := square) chart sq (label,height) ⟨hl,hh⟩)
  have nz := norm_pos_iff.mp (hpos.trans_le (Proof.FoldedSquareBufferTransfer.labelDerivative_lower
    (points := fittedPoints data param) (square := square) (label := label) (height := height) lowerBound sq hl hh diff))
  have same := parallel_congr_at (left := fittedPoints data param) (right := angularSlice data param) (first := square) (second := time)
    (FittedSquareLevels.fitted_at_log data param time) height
  exact (congrArg (fun curve : ℝ → Vec 3 => deriv curve label) same).symm.trans_ne nz

private theorem fitted_mass_lower {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (hp : 0 < param) (time : ℝ) {label : ℝ} (hl : label ∈ Ioo 0 wall) :
    timeWeight param time / timeRate param time * (1/4096) ≤ mass (angularSlice data param) param time label / Real.cos (3*label) := by
  have hj := (tube.regular time label 0 hl (by norm_num)).2.1
  have hw := (CylinderTailWeight.weight_pos hp.le time).le
  have hr : 0 ≤ timeRate param time := Real.sqrt_nonneg _
  convert mul_le_mul_of_nonneg_left hj (div_nonneg hw hr) using 1
  unfold mass measureSlice; ring

theorem local_chart {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    {amp time label : ℝ} (hl : label ∈ Icc 0 wall) {shape : ℝ → ℝ} (hs : ContDiff ℝ ∞ shape)
    (hh : amp * shape time ∈ heights) :
    ∃ value : Args → ℝ, ContinuousAt value (pack 0 amp time label) ∧ ∀ᶠ arg in 𝓝 (pack 0 amp time label),
      RadialDescent (Section data param arg.1.1.1) → arg.2 ∈ Ioo 0 wall →
      HasDerivAt (traceAt (points data param arg.1.1.1) param shape arg.1.2 arg.2) (value arg) arg.1.1.2 := by
  let site := (time,label)
  let origin := pack 0 amp time label
  have allowedZero : RadialDescent (Section data param 0) := by simpa only [Section,model_zero] using desc
  obtain ⟨field,smooth,agree⟩ := FoldedSixJetSliceChart.local_chart (site := site) tube desc
  let Germ := fun change (pos : ℝ × ℝ) => Function.uncurry (fiberField field change) =ᶠ[𝓝 pos] Function.uncurry (points data param change)
  have germs : ∀ᶠ arg : Parameter × (ℝ × ℝ) in 𝓝 (0,site), RadialDescent (Section data param arg.1) → Germ arg.1 arg.2 := by
    filter_upwards [eventually_eventually_nhds.mpr agree] with arg near allowed
    have incl : ContinuousAt (fun pos : ℝ × ℝ => (arg.1,pos)) arg.2 := by fun_prop
    filter_upwards [incl.tendsto near] with pos hg using hg allowed
  have fitted : Function.uncurry (fiberField field 0) =ᶠ[𝓝 site] Function.uncurry (angularSlice data param) := by
    simpa only [Germ,zero_points] using germs.self_of_nhds allowedZero
  have labelSigned : label ∈ labels := ⟨by linarith [hl.1,Real.pi_pos],hl.2⟩
  have tangentEq := (axis_germ fitted 1).self_of_nhds
  have pt : field (0,site) = angularSlice data param time label := fitted.self_of_nhds
  have cross : regularCross field (0,site) := by
    unfold regularCross
    rw [pt,show derivAxis 1 (fiberField field 0) site.1 site.2 = derivAxis 1 (angularSlice data param) time label from tangentEq]
    have unit := FoldedHessianMeridianCharts.fitted_unit data tube site
    have orth := FoldedContactFrameCalculus.unit_partial ((FoldedFittedCenterHessian.fitted_smooth tube site).differentiableAt (by decide))
      (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube)) 1
    apply norm_ne_zero_iff.mp
    rw [FoldedContactFrameCalculus.cross_norm unit orth]
    exact (FoldedHessianMeridianCharts.fitted_length (site := site) chart labelSigned).ne'
  have nonzero : column field (0,site) (amp*shape time) 0 ≠ 0 := by
    simp only [column,zero_smul,add_zero]
    have same : Function.uncurry (fun xx zz => parallelSlice (fiberField field 0) xx zz (amp*shape time)) =ᶠ[𝓝 site]
        Function.uncurry (fun xx zz => parallelSlice (angularSlice data param) xx zz (amp*shape time)) := by
      filter_upwards [fitted,normal_germ fitted] with pos he hn
      exact congrArg₂ (fun point normal => Real.cos (amp*shape time) • point + Real.sin (amp*shape time) • normal) he hn
    exact (axis_germ same 1).self_of_nhds.trans_ne (fitted_parallel_ne tube chart time labelSigned hh)
  have rs := raw_regular (pos := position origin) hp hs smooth cross nonzero
  let ampRaw := fun arg : Args => fun scale : ℝ => raw field param shape ((arg.1.1.1,scale),arg.1.2,arg.2)
  let slope := fun arg : Args => deriv (ampRaw arg) arg.1.1.2
  have joint : ContDiffAt ℝ 2 (Function.uncurry ampRaw) (origin,amp) :=
    rs.comp (f := fun pair : Args × ℝ => ((pair.1.1.1.1,pair.2),pair.1.1.2,pair.1.2)) (origin,amp) (by fun_prop)
  have slopeS : ContDiffAt ℝ 1 slope origin := (joint.fderiv_succ (g := fun arg : Args => arg.1.1.2) (by fun_prop)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  let density := fun arg : Args => baseMass field param (geometry arg)
  have ds : ContDiffAt ℝ 1 density origin := (mass_regular hp smooth cross).comp (f := geometry) origin (by fun_prop [geometry])
  obtain ⟨num,nc,nval⟩ := FoldedEulerWallDivision.cosine_chart hl slopeS
  obtain ⟨den,dc,dval⟩ := FoldedEulerWallDivision.cosine_chart hl ds
  have gc : ContinuousAt geometry origin := by fun_prop [geometry]
  have here := gc.tendsto germs
  have atWall : ∀ᶠ arg : Args in 𝓝 origin, RadialDescent (Section data param arg.1.1.1) → label = wall →
      Germ arg.1.1.1 (arg.1.2,wall) := by
    by_cases same : label = wall
    · have toWall : ContinuousAt (fun arg : Args => (arg.1.1.1,(arg.1.2,wall))) origin := by fun_prop
      have center : (origin.1.1.1,(origin.1.2,wall)) = (0,site) := by simp [origin,site,same]
      have near := toWall.tendsto.eventually (center.symm ▸ germs)
      filter_upwards [near] with arg h allowed _ using h allowed
    · exact Eventually.of_forall fun _ _ h => (same h).elim
  have signs : ∀ᶠ arg : Args in 𝓝 origin, RadialDescent (Section data param arg.1.1.1) → arg.2 ∈ Ioo 0 wall →
      num arg = slope arg / Real.cos (3*arg.2) ∧ den arg =
        mass (points data param arg.1.1.1) param arg.1.2 arg.2 / Real.cos (3*arg.2) := by
    filter_upwards [here,atWall] with arg germ wallGerm allowed interior
    have g := germ allowed
    have nr (hw : label = wall) : slope (arg.1,wall) = 0 := by
      have wg := wallGerm allowed hw
      have eqn : ampRaw (arg.1,wall) = fun _ => 0 := by
        funext scale
        exact (numerator_germ param (radialTrial shape scale) wg).self_of_nhds.trans
          (numerator_wall (section_reflects data _) param arg.1.2 (fun xx => scale*shape xx))
      simp [slope,eqn]
    have dr (hw : label = wall) : density (arg.1,wall) = 0 :=
      (mass_germ param (wallGerm allowed hw)).self_of_nhds.trans (mass_wall (section_reflects data _) param _)
    refine ⟨nval arg interior.2.ne nr,(dval arg interior.2.ne dr).trans ?_⟩
    exact congrArg (· / Real.cos (3*arg.2)) (mass_germ param g).self_of_nhds
  have denPos : 0 < den origin := by
    have labelClosure : label ∈ closure (Ioo (0:ℝ) wall) := by rwa [closure_Ioo (by positivity : (0:ℝ) ≠ wall)]
    haveI := mem_closure_iff_nhdsWithin_neBot.mp labelClosure
    let move := fun angle => pack 0 amp time angle
    have moveC : ContinuousAt move label := by dsimp [move,pack]; fun_prop
    let lower := timeWeight param time / timeRate param time * (1/4096)
    have pos : 0 < lower := mul_pos (div_pos (CylinderTailWeight.weight_pos hp.le _) (Real.sqrt_pos.mpr (by positivity))) (by norm_num)
    apply pos.trans_le
    apply ge_of_tendsto ((dc.comp (f := move) moveC).continuousWithinAt (s := Ioo 0 wall)).tendsto
    filter_upwards [moveC.continuousWithinAt.tendsto.eventually signs,self_mem_nhdsWithin] with angle fact inside
    have eqn := (fact allowedZero inside).2
    change den (move angle) = mass (points data param 0) param time angle / Real.cos (3*angle) at eqn
    rw [zero_points] at eqn
    exact (fitted_mass_lower tube hp time inside).trans_eq eqn.symm
  refine ⟨fun arg => num arg / den arg,nc.div dc denPos.ne',?_⟩
  have pc : ContinuousAt position origin := by fun_prop [position]
  filter_upwards [pc.tendsto (rs.eventually (by decide)),here,signs] with arg regular germ fact allowed inside
  obtain ⟨numEq,denEq⟩ := fact allowed inside
  have cs : Real.cos (3*arg.2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1,Real.pi_pos],by dsimp [wall] at inside; linarith [inside.2]⟩).ne'
  have identity : traceAt (points data param arg.1.1.1) param shape arg.1.2 arg.2 =
      fun scale => ampRaw arg scale / mass (points data param arg.1.1.1) param arg.1.2 arg.2 := by
    funext scale
    rw [traceAt,trace_eq _ cs]
    exact congrArg (· / _) (numerator_germ param (radialTrial shape scale) (germ allowed)).self_of_nhds.symm
  change ContDiffAt ℝ 2 (raw field param shape) (position arg) at regular
  have diff : DifferentiableAt ℝ (ampRaw arg) arg.1.1.2 := (regular.differentiableAt (by decide)).comp
    (f := fun scale => ((arg.1.1.1,scale),arg.1.2,arg.2)) arg.1.1.2 (by fun_prop)
  rw [identity]
  change HasDerivAt _ (num arg / den arg) _
  rw [numEq,denEq,div_div_div_cancel_right₀ cs]
  exact diff.hasDerivAt.div_const _

end Cartan.FoldedEulerAmplitudeChart
