import Cartan.Lib.FoldedPreparedMassControl
import Cartan.Lib.FoldedLogEnergyTails
import Cartan.Lib.FoldedOrbitGapContinuity
import Cartan.Lib.CylinderChamberDensity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.FoldedGatedEnergyIntegrability

open Folded SharpContinuation FoldedCenterPreparation FoldedPreparedLogSection FoldedPreparedMassControl
open FoldedPrescribedVolumePairing FoldedEnergyTesting

abbrev chamber : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 (Real.pi / 6)

theorem stripMeasure_eq : stripMeasure = (volume : Measure (ℝ × ℝ)).restrict chamber := by
  simpa only [Measure.restrict_univ, stripMeasure, chamber, Measure.volume_eq_prod] using
    (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) univ (Ioo (0 : ℝ) (Real.pi / 6)))

private theorem density_continuousAt {param : ℝ} {sectionMap : Field (Vec 4)} {site : ℝ × ℝ}
    (nonneg : 0 ≤ param) (inside : site ∈ chamber) (buffer : SectionBuffer sectionMap)
    (regular : ContDiffAt ℝ 1 (Function.uncurry (sectionSlice sectionMap)) site) {height : Field ℝ}
    (smooth : ContDiffAt ℝ 1 (Function.uncurry height) site) : ContinuousAt (energyDensity param sectionMap height) site := by
  let points := sectionSlice sectionMap
  let slice := fun arg : ℝ × ℝ => measureSlice points param arg.1 arg.2
  let partialField := fun axis => Function.uncurry (derivAxis axis points)
  have curveCont : ContinuousAt (Function.uncurry points) site := regular.continuousAt
  have partialCont (axis : Fin 2) : ContinuousAt (partialField axis) site :=
    (CylinderInteriorPartialJets.axis_regular (order := 0) axis regular).continuousAt
  have heightPartial (axis : Fin 2) : ContinuousAt (Function.uncurry (derivAxis axis height)) site :=
    (CylinderInteriorPartialJets.axis_regular (order := 0) axis smooth).continuousAt
  have rate := ((CylinderTailWeight.rate_continuous param).comp continuous_fst).continuousAt (x := site)
  have weight := ((CylinderTailWeight.weight_continuous nonneg).comp continuous_fst).continuousAt (x := site)
  have velocity := rate.smul (partialCont 0)
  have frame := FoldedVolumeAngularFrame.angular_frame buffer site.1 inside.2 (height := 0) (by norm_num)
  have tangentNe : deriv (points site.1) site.2 ≠ 0 := by simpa [points, parallelSlice] using frame.2.1
  have normalUnit : ‖sliceNormal points site.1 site.2‖ = 1 := by
    simpa only [FoldedTubeDualCoordinate.heightVelocity, Real.sin_zero, Real.cos_zero, neg_zero,
      zero_smul, one_smul, zero_add] using frame.2.2.1
  have crossNe : crossVec (points site.1 site.2) (derivAxis 1 points site.1 site.2) ≠ 0 :=
    NormedSpace.norm_normalize_eq_one_iff.mp normalUnit
  have crossCont := FoldedOrbitGapContinuity.cross_continuous.continuousAt.comp (curveCont.prodMk (partialCont 1))
  have normal : ContinuousAt (Function.uncurry (sliceNormal points)) site :=
    (crossCont.norm.inv₀ (norm_ne_zero_iff.mpr crossNe)).smul crossCont
  have length : ContinuousAt (fun arg => (slice arg).length) site := (partialCont 1).norm
  have lenNe : (slice site).length ≠ 0 := norm_ne_zero_iff.mpr tangentNe
  have speed : ContinuousAt (fun arg => (slice arg).speed) site := velocity.inner normal
  have drift : ContinuousAt (fun arg => (slice arg).drift) site :=
    (velocity.inner (partialCont 1)).div (length.pow 2) (pow_ne_zero 2 lenNe)
  have gapProd : ContinuousAt (fun arg : ℝ × ℝ => ∏ index : Fin 3, sliceGap (points arg.1 arg.2) index) site := by
    have term (index : Fin 3) : ContinuousAt (fun arg : ℝ × ℝ => sliceGap (points arg.1 arg.2) index) site :=
      (FoldedOrbitGapForms.gap_continuous index).continuousAt.comp curveCont
    simp only [Fin.prod_univ_three]
    exact ((term 0).mul (term 1)).mul (term 2)
  have cosine : ContinuousAt (fun arg : ℝ × ℝ => Real.cos (3 * arg.2)) site := by fun_prop
  have cosPos : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
  have jac : ContinuousAt (fun arg => (slice arg).jac) site := (length.mul gapProd).div cosine cosPos.ne'
  have rateNe := (show 0 < timeRate param site.1 from zero_lt_one.trans_le (CylinderTailWeight.rate_ge_one nonneg _)).ne'
  have massCont : ContinuousAt (mass param sectionMap) site :=
    (((weight.div rate rateNe).mul (continuousAt_const.mul cosine)).mul jac).mul
      (continuousAt_const.add (speed.pow 2)).sqrt
  have timeCont := (rate.mul (heightPartial 0)).sub (drift.mul (heightPartial 1))
  have slope : ContinuousAt (Function.uncurry (slopeSq param sectionMap height)) site :=
    ((timeCont.pow 2).div (continuousAt_const.add (speed.pow 2))
      (show (1 : ℝ) + (slice site).speed ^ 2 ≠ 0 by positivity)).add
      (((heightPartial 1).pow 2).div (length.pow 2) (pow_ne_zero 2 lenNe))
  exact massCont.mul ((smooth.continuousAt.pow 2).add slope)

theorem density_continuousOn {moving : MovingData} {param : ℝ} {rows : BandRows}
    (nonneg : 0 ≤ param) (tube : BufferedTube moving param) (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} (smooth : ChamberSmooth height) :
    ContinuousOn (energyDensity param (roundSection moving rows) height) chamber := by
  have domain : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  intro site inside
  have valid : site.2 ∈ FoldedSquareTube.labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  exact (density_continuousAt nonneg inside buffer (sectionSlice_c1 tube smoothRows buffer.radial site valid)
    (((smooth site inside).contDiffAt (domain.mem_nhds inside)).of_le (by simp))).continuousWithinAt

theorem gated_integrable {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection moving rows) height) :
    Integrable (energyDensity param (roundSection moving rows) height) stripMeasure := by
  obtain ⟨bound, boundPos, major⟩ := mass_le_weight positive.le tube cylinder caps buffer
  let loss : ℝ := (1 / 2 ^ 23) ^ 2 + (1 / 120000) ^ 2
  let angles := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (Real.pi / 6))
  have : IsFiniteMeasure angles := ⟨by simp [angles]⟩
  have finite : Integrable (fun site : ℝ × ℝ => bound * timeWeight param site.1 * loss) stripMeasure :=
    (((FoldedLogEnergyTails.integrable_weight positive).const_mul bound).mul_const loss).comp_fst angles
  apply finite.mono'
  · rw [stripMeasure_eq]
    exact (density_continuousOn positive.le tube (fun band => (caps band).1) buffer smooth).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioo)
  filter_upwards [ae_interior] with site inside
  have valid : site.2 ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  let sectionMap := roundSection moving rows
  have sqPos := FoldedBufferedEnergyMass.slopeSq_nonneg param sectionMap height site.1 site.2
  have termPos := add_nonneg (sq_nonneg (height site.1 site.2)) sqPos
  have massPos : 0 ≤ mass param sectionMap site := mul_nonneg (sliceMass_nonneg positive.le buffer inside) (Real.sqrt_nonneg _)
  have heightLe := pow_le_pow_left₀ (abs_nonneg _) (gate.1 site.1 site.2 valid) 2
  have slopeLe := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gate.2 site.1 site.2 inside) 2
  rw [sq_abs] at heightLe
  rw [Real.sq_sqrt sqPos] at slopeLe
  have densityPos : 0 ≤ energyDensity param (roundSection moving rows) height site := mul_nonneg massPos termPos
  rw [Real.norm_eq_abs, abs_of_nonneg densityPos]
  exact mul_le_mul (major site inside) (add_le_add heightLe slopeLe) termPos
    (mul_nonneg boundPos (CylinderTailWeight.weight_pos positive.le _).le)

theorem test_integrable {moving : MovingData} {param : ℝ} {rows : BandRows}
    (nonneg : 0 ≤ param) (tube : BufferedTube moving param) (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (test : chamberTests) :
    Integrable (energyDensity param (roundSection moving rows) (testField test)) stripMeasure := by
  obtain ⟨smooth, compact, support⟩ := CylinderChamberDensity.test_properties test
  let sectionMap := roundSection moving rows
  let density := energyDensity param sectionMap (testField test)
  have cont := density_continuousOn nonneg tube smoothRows buffer (height := testField test) smooth.contDiffOn
  have bounded : IntegrableOn density (tsupport test.val) (volume : Measure (ℝ × ℝ)) :=
    (cont.mono support).integrableOn_compact compact
  have vanish {site : ℝ × ℝ} (outside : site ∉ tsupport test.val) : density site = 0 := by
    have eqZero := notMem_tsupport_iff_eventuallyEq.mp outside
    have radialLimit : Tendsto (fun arg : ℝ => (arg,site.2)) (𝓝 site.1) (𝓝 site) := continuousAt_id.prodMk continuousAt_const
    have angularLimit : Tendsto (fun arg : ℝ => (site.1,arg)) (𝓝 site.2) (𝓝 site) := continuousAt_const.prodMk continuousAt_id
    have radial : (fun arg => test.val (arg,site.2)) =ᶠ[𝓝 site.1] (fun _ => 0) := eqZero.comp_tendsto radialLimit
    have angular : (fun arg => test.val (site.1,arg)) =ᶠ[𝓝 site.2] (fun _ => 0) := eqZero.comp_tendsto angularLimit
    have angleZero : deriv (testField test site.1) site.2 = 0 := angular.deriv_eq.trans (deriv_const _ _)
    simp [density, energyDensity, slopeSq, derivAxis, testField, eqZero.self_of_nhds, radial.deriv_eq, angleZero]
  exact (bounded.integrable_of_forall_notMem_eq_zero (fun site outside => vanish outside)).mono_measure
    (stripMeasure_eq ▸ Measure.restrict_le_self)

theorem prescribed_unit_test {moving : MovingData} {dim : ℕ} {rows : BandRows} {tolerance : ℝ}
    {force : Vec (dim + 6) → ℝ} (ready : preparedCenter moving dim tolerance rows force)
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim)) (cylinder : CylinderBounds moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows)) (small : SmallVolumeDerivative dim (roundSection moving rows) force)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {height : Field ℝ} (smooth : ChamberSmooth height)
    (gate : ClosedJet (parameter dim) (roundSection moving rows) height) {test : chamberTests}
    (unitTest : UnitTest (parameter dim) (roundSection moving rows) test) :
    |∫ site, prescribedPairing (roundSection moving rows) force axis height (testField test) site ∂stripMeasure| ≤
      (1 / 65536) * energyNorm (parameter dim) (roundSection moving rows) height := by
  have caps : SmoothCapRows (fittedRows moving (parameter dim)) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  exact (volumePairing_bound ready buffer positive.le small unit gate _
    (gated_integrable positive tube cylinder caps buffer smooth gate)
    (test_integrable positive.le tube (fun band => (caps band).1) buffer test)).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) unitTest) (by norm_num))

end Cartan.FoldedGatedEnergyIntegrability
