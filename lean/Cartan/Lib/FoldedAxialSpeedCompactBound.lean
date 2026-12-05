import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.FoldedAxialRadiusDerivatives

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedAxialSpeedCompactBound

open Folded SharpContinuation FoldedCenterPreparation FoldedAxialRadiusDerivatives

private theorem scaled_rate {param : ℝ} (positive : 0 < param) (time : ℝ) :
    timeRate param time * Real.exp time = √(Real.exp time ^ 2 + param) := by
  rw [timeRate, two_mul, Real.exp_add, ← sq, show 1 + param / Real.exp time ^ 2 =
    (Real.exp time ^ 2 + param) / Real.exp time ^ 2 by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Real.exp_pos _).le, div_mul_cancel₀ _ (Real.exp_pos _).ne']

private theorem pull_rates {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field lift : Field Target} (smooth : ContDiff ℝ ∞ (uncurry lift))
    (reads : ∀ time label, label ∈ labels → field time label = lift (Real.exp time) label)
    (time : ℝ) {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    derivAxis 0 field time label = Real.exp time • derivAxis 0 lift (Real.exp time) label ∧
    derivAxis 1 field time label = derivAxis 1 lift (Real.exp time) label := by
  have allowed {angle : ℝ} (ha : angle ∈ Ioo (0 : ℝ) (Real.pi / 6)) : angle ∈ labels :=
    ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
  have radial : DifferentiableAt ℝ (fun radius => lift radius label) (Real.exp time) :=
    (smooth.differentiable (by simp) _).comp (f := fun radius : ℝ => (radius,label)) _
      (differentiableAt_id.prodMk (differentiableAt_const label))
  have chain := radial.hasDerivAt.scomp time (Real.hasDerivAt_exp time)
  refine ⟨(chain.congr_of_eventuallyEq (Eventually.of_forall fun next => reads next label (allowed inside))).deriv, ?_⟩
  change deriv (field time) label = deriv (lift (Real.exp time)) label
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds inside] with angle ha using reads time angle (allowed ha)

theorem jetBound_of_radius_lift {data : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {angular lift : Field ℝ}
    (smooth : ContDiff ℝ ∞ (uncurry lift))
    (reads : ∀ time label, label ∈ labels → angular time label = lift (Real.exp time) label) :
    ∃ bound : ℝ, FoldedGateSpeedTransfer.JetBoundOn param (roundSection data rows) angular (Iic 0) bound := by
  let center := radiusSlice data rows
  let box := Icc (0 : ℝ) 1 ×ˢ labels
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have regular : ContDiff ℝ ∞ (uncurry center) := contDiff_iff_contDiffAt.mpr (radiusSlice_smooth tube rows cap buffer)
  let along := uncurry (derivAxis 1 center)
  let factor := fun site : ℝ × ℝ => √(site.1 ^ 2 + param)
  let velocity := fun site => factor site • uncurry (derivAxis 0 center) site
  let drift := fun site => ⟪velocity site, along site⟫_ℝ / ‖along site‖ ^ 2
  let radial := fun site => factor site * uncurry (derivAxis 0 lift) site
  let angle := uncurry (derivAxis 1 lift)
  let majorant := fun site => √((radial site - drift site * angle site) ^ 2 + angle site ^ 2 / ‖along site‖ ^ 2)
  have partialCont {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target] {field : Field Target}
      (reg : ContDiff ℝ ∞ (uncurry field)) (index : Fin 2) : Continuous (uncurry (derivAxis index field)) :=
    continuous_iff_continuousAt.mpr fun site => (FoldedRoundSectionRegularity.partial_smooth (reg.contDiffAt (x := site)) index).continuousAt
  have alongCont : Continuous along := partialCont regular 1
  have factorCont : Continuous factor := (continuous_fst.pow 2 |>.add continuous_const).sqrt
  have velocityCont : Continuous velocity := factorCont.smul (partialCont regular 0)
  have nonzero (site : ℝ × ℝ) (member : site ∈ box) : along site ≠ 0 :=
    FoldedSignedParallelCoordinates.speed_signed buffer (compactAxis_lt site.1) member.2
  have driftCont : ContinuousOn drift box := (velocityCont.inner alongCont).continuousOn.div
    (alongCont.norm.pow 2).continuousOn (fun site member => pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero site member)))
  have radialCont : Continuous radial := factorCont.mul (partialCont smooth 0)
  have angleCont : Continuous angle := partialCont smooth 1
  have majorCont : ContinuousOn majorant box := (((radialCont.continuousOn.sub
    (driftCont.mul angleCont.continuousOn)).pow 2).add ((angleCont.pow 2).continuousOn.div
      (alongCont.norm.pow 2).continuousOn fun site member => pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero site member)))).sqrt
  obtain ⟨valueBound, values⟩ := compact.exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨slopeBound, slopes⟩ := compact.exists_bound_of_continuousOn majorCont
  have memBox {time label : ℝ} (ht : time ≤ 0) (hl : label ∈ labels) : (Real.exp time,label) ∈ box :=
    ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ht⟩,hl⟩
  refine ⟨max valueBound slopeBound, ?_, ?_⟩
  · intro time ht label hl
    rw [reads time label hl]
    exact (values _ (memBox ht hl)).trans (le_max_left ..)
  · intro time ht label hl
    let site := (Real.exp time,label)
    have member : site ∈ box := memBox ht ⟨by linarith [hl.1,Real.pi_pos],hl.2.le⟩
    let points := sectionSlice (roundSection data rows)
    obtain ⟨fieldTime, fieldAngle⟩ := pull_rates smooth reads time hl
    obtain ⟨centerTime, centerAngle⟩ := pull_rates (field := points) regular
      (fun arg lab _ => congrFun (radiusSlice_exp data rows arg).symm lab) time hl
    have rate := scaled_rate positive time
    have vel : timeRate param time • derivAxis 0 points time label = velocity site := by
      rw [centerTime, smul_smul, rate]; rfl
    have scalar : timeRate param time * derivAxis 0 angular time label = radial site := by
      rw [fieldTime, smul_eq_mul, ← mul_assoc, rate]; rfl
    have compare : √(slopeSq param (roundSection data rows) angular time label) ≤ majorant site := by
      apply Real.sqrt_le_sqrt
      change (_ - (⟪timeRate param time • derivAxis 0 points time label, derivAxis 1 points time label⟫_ℝ /
        ‖derivAxis 1 points time label‖^2) * _) ^ 2 / (1 + _ ^ 2) + _ ≤ _
      rw [scalar, vel, centerAngle, fieldAngle]
      apply add_le_add
      · exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
      · change _ / ‖derivAxis 1 points time label‖ ^ 2 ≤ _
        rw [centerAngle]; exact le_rfl
    exact compare.trans ((le_abs_self _).trans ((slopes site member).trans (le_max_right ..)))

end Cartan.FoldedAxialSpeedCompactBound
