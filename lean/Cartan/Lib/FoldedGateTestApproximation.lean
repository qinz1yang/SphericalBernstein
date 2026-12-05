import Cartan.Lib.FoldedEnergyWallControl
import Cartan.Lib.FoldedPrescribedEnergyTests
import Cartan.Lib.ChamberTrialClipEnergy
import Cartan.Spec.folded_gate_height_test_closure

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.FoldedGateTestApproximation

open Folded SharpContinuation FoldedCenterPreparation FoldedEnergyTesting FoldedPrescribedVolumePairing
open FoldedGatedEnergyIntegrability FoldedRadialEnergyCutoff FoldedEnergyWallControl ChamberTrialClipEnergy

def angularMask (index : ℕ) := clip edge index (fun _ => 1)

private theorem angular_mem (index : ℕ) (label : ℝ) : angularMask index label ∈ Icc (0 : ℝ) 1 := by
  have lo := ChamberTrialCutoff.wall_mem index label
  have hi := ChamberTrialCutoff.wall_mem index (edge-label)
  simp only [angularMask, clip, one_mul]
  exact ⟨mul_nonneg lo.1 hi.1, (mul_le_of_le_one_right lo.1 hi.2).trans lo.2⟩

def cut (radial angular : ℕ) (height : Field ℝ) : Field ℝ := fun time label =>
  mask radial time * angularMask angular label * height time label

theorem cut_test (radial angular : ℕ) {height : Field ℝ} (smooth : ChamberSmooth height) :
    Function.uncurry (cut radial angular height) ∈ chamberTests := by
  let ray := (radial : ℝ) + 1
  let gap := Real.exp (-2 * ChamberTrialCutoff.width angular)
  let box := Icc (-ray) ray ×ˢ Icc gap (edge - gap)
  let field := Function.uncurry (cut radial angular height)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have support : Function.support field ⊆ box := by
    intro site member
    change mask radial site.1 * angularMask angular site.2 * height site.1 site.2 ≠ 0 at member
    obtain ⟨radNe, angNe⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp member).1
    exact ⟨abs_le.mp (le_of_lt (lt_of_not_ge (fun outside => radNe (mask_zero outside)))), clip_support _ _ _ angNe⟩
  have core : tsupport field ⊆ chamber := (closure_minimal support compact.isClosed).trans fun site member =>
    ⟨mem_univ _, (Real.exp_pos _).trans_le member.2.1, member.2.2.trans_lt (sub_lt_self _ (Real.exp_pos _))⟩
  have reg : ContDiffOn ℝ ∞ field chamber := (((mask_smooth radial).comp contDiff_fst).contDiffOn.mul
    ((clip_smooth contDiff_const edge angular).comp contDiff_snd).contDiffOn).mul smooth
  refine Submodule.subset_span ⟨contDiff_iff_contDiffAt.mpr (fun site => ?_), HasCompactSupport.of_support_subset_isCompact compact support, core⟩
  by_cases active : site ∈ tsupport field
  · exact reg.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (core active))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp active)

private def factor (radial angular : ℕ) : Field ℝ := fun time label => 1 - mask radial time * angularMask angular label

private theorem factor_smooth (radial angular : ℕ) : ContDiff ℝ ∞ (Function.uncurry (factor radial angular)) :=
  contDiff_const.sub (((mask_smooth radial).comp contDiff_fst).mul ((clip_smooth contDiff_const edge angular).comp contDiff_snd))

private theorem factor_sq (radial angular : ℕ) (site : ℝ × ℝ) : factor radial angular site.1 site.2 ^ 2 ≤ 1 := by
  have rad := mask_mem radial site.1
  have ang := angular_mem angular site.2
  have product := (mul_le_of_le_one_right rad.1 ang.2).trans rad.2
  let size := mask radial site.1 * angularMask angular site.2
  change (1 - size) ^ 2 ≤ 1
  have nonneg : 0 ≤ size := mul_nonneg rad.1 ang.1
  have bound : size ≤ 1 := product
  nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr bound), nonneg]

private theorem factor_slope (param : ℝ) (sectionMap : Field (Vec 4)) (radial angular : ℕ) (site : ℝ × ℝ)
    {gain : ℝ} (bound : |deriv (mask radial) site.1| ≤ gain) :
    let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
    slopeSq param sectionMap (factor radial angular) site.1 site.2 ≤ 2 * (timeRate param site.1 ^ 2 * gain ^ 2 +
      (mask radial site.1 * deriv (angularMask angular) site.2) ^ 2 * angularCoeff slice) := by
  let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
  let rate := timeRate param site.1
  let timePart := deriv (mask radial) site.1 * angularMask angular site.2
  let anglePart := mask radial site.1 * deriv (angularMask angular) site.2
  have timeEq : derivAxis 0 (factor radial angular) site.1 site.2 = -timePart := by
    change deriv (fun time : ℝ => 1 - mask radial time * angularMask angular site.2) site.1 = -timePart
    rw [deriv_const_sub, deriv_mul_const ((mask_smooth radial).differentiable (by simp) site.1)]
  have angleEq : derivAxis 1 (factor radial angular) site.1 site.2 = -anglePart := by
    have smoothAngle : ContDiff ℝ ∞ (angularMask angular) := clip_smooth contDiff_const edge angular
    change deriv (fun label : ℝ => 1 - mask radial site.1 * angularMask angular label) site.2 = -anglePart
    rw [deriv_const_sub, deriv_const_mul _ (smoothAngle.differentiable (by simp) site.2)]
  have angleMem := angular_mem angular site.2
  have small : |timePart| ≤ gain := by
    rw [show |timePart| = _ from abs_mul .., abs_of_nonneg angleMem.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) angleMem.2).trans bound
  have timeLe := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp small).1 (abs_le.mp small).2) (sq_nonneg rate)
  let denom := 1 + slice.speed ^ 2
  have denomOne : 1 ≤ denom := le_add_of_nonneg_right (sq_nonneg _)
  have denomPos := zero_le_one.trans denomOne
  have sumLe : (rate * -timePart - slice.drift * -anglePart) ^ 2 ≤
      2 * (rate ^ 2 * timePart ^ 2 + slice.drift ^ 2 * anglePart ^ 2) := by
    nlinarith only [sq_nonneg (rate * timePart + slice.drift * anglePart)]
  have timeDrop := (div_le_self (mul_nonneg (sq_nonneg rate) (sq_nonneg timePart)) denomOne).trans timeLe
  have angularNonneg := div_nonneg (sq_nonneg anglePart) (sq_nonneg slice.length)
  dsimp only
  change (rate * derivAxis 0 (factor radial angular) site.1 site.2 - slice.drift * derivAxis 1 (factor radial angular) site.1 site.2) ^ 2 / denom +
    derivAxis 1 (factor radial angular) site.1 site.2 ^ 2 / slice.length ^ 2 ≤ _
  rw [timeEq, angleEq, neg_sq]
  change _ ≤ 2 * (rate ^ 2 * gain ^ 2 + anglePart ^ 2 * (slice.drift ^ 2 / denom + 1 / slice.length ^ 2))
  calc
    _ ≤ 2 * (rate ^ 2 * timePart ^ 2 + slice.drift ^ 2 * anglePart ^ 2) / denom + anglePart ^ 2 / slice.length ^ 2 :=
      add_le_add_left (div_le_div_of_nonneg_right sumLe denomPos) _
    _ = 2 * (rate ^ 2 * timePart ^ 2 / denom) + 2 * (anglePart ^ 2 * (slice.drift ^ 2 / denom)) + anglePart ^ 2 / slice.length ^ 2 := by ring
    _ ≤ 2 * (rate ^ 2 * gain ^ 2) + 2 * (anglePart ^ 2 * (slice.drift ^ 2 / denom)) + 2 * (anglePart ^ 2 / slice.length ^ 2) := by
      linarith only [timeDrop, angularNonneg]
    _ = _ := by ring

private theorem energy_germ {param : ℝ} {sectionMap : Field (Vec 4)} {first second : Field ℝ} {site : ℝ × ℝ}
    (same : Function.uncurry first =ᶠ[𝓝 site] Function.uncurry second) :
    energyDensity param sectionMap first site = energyDensity param sectionMap second site := by
  have radial : Tendsto (fun time : ℝ => (time,site.2)) (𝓝 site.1) (𝓝 site) := continuousAt_id.prodMk continuousAt_const
  have angle : Tendsto (fun label : ℝ => (site.1,label)) (𝓝 site.2) (𝓝 site) := continuousAt_const.prodMk continuousAt_id
  have atSite : first site.1 site.2 = second site.1 site.2 := same.eq_of_nhds
  have dx : derivAxis 0 first site.1 site.2 = derivAxis 0 second site.1 site.2 := (same.comp_tendsto radial).deriv_eq
  have dz : derivAxis 1 first site.1 site.2 = derivAxis 1 second site.1 site.2 := (same.comp_tendsto angle).deriv_eq
  simp only [energyDensity, slopeSq, atSite, dx, dz]

private theorem error_identity (radial angular : ℕ) (height : Field ℝ) :
    height - cut radial angular height = factor radial angular * height := by
  funext time label
  change _ - (mask radial time * angularMask angular label * height time label) = (1 - mask radial time * angularMask angular label) * height time label
  ring

theorem angular_energy_approximation {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (decay : 2 < 3 / param) (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (continuous : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (zero : ∀ time, height time 0 = 0) (gate : ClosedJet param (roundSection moving rows) height) (radial : ℕ)
    (radFinite : Integrable (energyDensity param (roundSection moving rows) (height - trimmed radial height)) stripMeasure) :
    Tendsto (fun index => energySq param (roundSection moving rows) (height - cut radial index height)) atTop
      (𝓝 (energySq param (roundSection moving rows) (height - trimmed radial height))) := by
  let sectionMap := roundSection moving rows
  let original := energyDensity param sectionMap height
  let error := fun index => energyDensity param sectionMap (height - cut radial index height)
  let limit := energyDensity param sectionMap (height - trimmed radial height)
  let radius := (radial : ℝ) + 1
  let window := Icc (-radius) radius
  let active := window.indicator (fun _ => (1 : ℝ))
  obtain ⟨massBound, boundNonneg, massControl⟩ := FoldedPreparedMassControl.mass_le_weight positive.le tube cylinder caps buffer
  obtain ⟨gain, gainPos, radialGain⟩ := mask_deriv_bound
  obtain ⟨side, sidePos, angularGain⟩ := ChamberTrialCutoff.exists_transition_bound
  obtain ⟨face, facePos, faces⟩ := wall_cost positive.le tube cylinder caps buffer smooth continuous zero gate radius
  let env := envelope edge side 0 face
  let angles := (volume : Measure ℝ).restrict (Ioo 0 edge)
  have : IsFiniteMeasure angles := ⟨by simp [angles]⟩
  have majorWall : Integrable (fun site : ℝ × ℝ => active site.1 * env site.2) stripMeasure :=
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (measure_Icc_lt_top.ne))).mul_prod
      (envelope_integrable (show 0 ≤ edge by exact div_nonneg Real.pi_pos.le (by norm_num)) side 0 face)
  let major := fun site : ℝ × ℝ => 2 * original site +
    (4 * massBound * gain ^ 2) * (timeWeight param site.1 * timeRate param site.1 ^ 2) + 4 * (active site.1 * env site.2)
  have finite : Integrable major stripMeasure := (((gated_integrable positive tube cylinder caps buffer smooth gate).const_mul 2).add
    (((weight_rate_integrable positive decay).const_mul (4 * massBound * gain ^ 2)).comp_fst angles)).add (majorWall.const_mul 4)
  have domain : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  have measurable (index : ℕ) : AEStronglyMeasurable (error index) stripMeasure := by
    rw [stripMeasure_eq]
    apply ContinuousOn.aestronglyMeasurable _ domain.measurableSet
    apply density_continuousOn positive.le tube (fun band => (caps band).1) buffer
    rw [error_identity]; exact (factor_smooth radial index).contDiffOn.mul smooth
  have bound (index : ℕ) : ∀ᵐ site ∂stripMeasure, ‖error index site‖ ≤ major site := by
    filter_upwards [ae_interior] with site inside
    let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
    let weight := mass param sectionMap site * angularCoeff slice * height site.1 site.2 ^ 2
    let timeTerm := timeRate param site.1 ^ 2 * gain ^ 2
    let angleTerm := (mask radial site.1 * deriv (angularMask index) site.2) ^ 2 * angularCoeff slice
    have mPos : 0 ≤ mass param sectionMap site := mul_nonneg (sliceMass_nonneg positive.le buffer inside) (Real.sqrt_nonneg _)
    have wPos : 0 ≤ weight := mul_nonneg (mul_nonneg mPos (angularCoeff_nonneg _)) (sq_nonneg _)
    have wallBound : weight * (mask radial site.1 * deriv (angularMask index) site.2) ^ 2 ≤ active site.1 * env site.2 := by
      by_cases member : site.1 ∈ window
      · rw [show active site.1 = 1 from indicator_of_mem member _, one_mul]
        have both := faces site member inside
        have clip := clip_energy inside wPos facePos sidePos angularGain (differentiableAt_const (c := (1 : ℝ))) index
          (grad := 0) (by simp) (by simpa using both.1) (by simpa using both.2)
        apply le_trans _ clip
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
          (by simpa only [one_pow] using pow_le_pow_left₀ (mask_mem radial site.1).1 (mask_mem radial site.1).2 2)) wPos
      · have outside : radius ≤ |site.1| := (lt_of_not_ge fun h => member (abs_le.mp h)).le
        rw [mask_zero outside, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero,
          show active site.1 = 0 from indicator_of_notMem member _, zero_mul]
    have valid : site.2 ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
    have hsq : height site.1 site.2 ^ 2 ≤ 1 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((gate.1 site.1 site.2 valid).trans (by norm_num : (1 / 2 ^ 23 : ℝ) ≤ 1)) 2
    have fr := factor_sq radial index site
    have fPos := FoldedBufferedEnergyMass.slopeSq_nonneg param sectionMap height site.1 site.2
    have slopes := product_slope (param := param) (sectionMap := sectionMap)
      ((factor_smooth radial index).differentiable (by simp) site)
      (((smooth site ⟨mem_univ _,inside⟩).contDiffAt (domain.mem_nhds ⟨mem_univ _,inside⟩)).differentiableAt (by simp))
    have sumLe := add_le_add (mul_le_of_le_one_left fPos fr) (mul_le_mul_of_nonneg_left
      (factor_slope param sectionMap radial index site (radialGain radial site.1)) (sq_nonneg (height site.1 site.2)))
    have ePos : 0 ≤ error index site := mul_nonneg mPos (add_nonneg (sq_nonneg _) (FoldedBufferedEnergyMass.slopeSq_nonneg ..))
    rw [Real.norm_eq_abs, abs_of_nonneg ePos]
    change energyDensity param sectionMap (height - cut radial index height) site ≤ major site
    rw [error_identity]
    change mass param sectionMap site * ((factor radial index site.1 site.2 * height site.1 site.2) ^ 2 +
      slopeSq param sectionMap (factor radial index * height) site.1 site.2) ≤ _
    rw [mul_pow]
    calc
      _ ≤ mass param sectionMap site * (height site.1 site.2 ^ 2 + 2 * (slopeSq param sectionMap height site.1 site.2 +
        height site.1 site.2 ^ 2 * (2 * (timeTerm + angleTerm)))) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_of_le_one_left (sq_nonneg _) fr) (slopes.trans (mul_le_mul_of_nonneg_left sumLe (by norm_num)))) mPos
      _ ≤ _ := by
        have radialCost := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right mPos hsq).trans (massControl site inside))
          (mul_nonneg (sq_nonneg (timeRate param site.1)) (sq_nonneg gain))
        dsimp only [major, original, energyDensity, timeTerm, angleTerm, weight] at *
        nlinarith only [radialCost, wallBound, mul_nonneg mPos (sq_nonneg (height site.1 site.2))]
  have pointLimit : ∀ᵐ site ∂stripMeasure, Tendsto (fun index => error index site) atTop (𝓝 (limit site)) := by
    filter_upwards [ae_interior] with site inside
    apply tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    filter_upwards [clip_eventually inside (fun _ _ => (1 : ℝ))] with index flat
    apply energy_germ
    filter_upwards [continuousAt_snd.eventually flat] with arg same
    change height arg.1 arg.2 - mask radial arg.1 * angularMask index arg.2 * height arg.1 arg.2 = _
    rw [show angularMask index arg.2 = 1 from same, mul_one]; rfl
  have changeInt := tendsto_integral_of_dominated_convergence major measurable finite bound pointLimit
  rw [energySq_eq_integral radFinite]
  exact changeInt.congr fun index => (energySq_eq_integral (finite.mono' (measurable index) (bound index))).symm

theorem fine_test_closure : Spec.folded_gate_height_test_closure := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff, positive, stable⟩ := FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap time interval map height solution gate
  have buffer := stable rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have dimLe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have paramPos : 0 < param := div_pos (by norm_num) (by linarith)
  have decay : 2 < 3 / param := by dsimp [param, parameter]; rw [div_div_eq_mul_div]; linarith
  have zero (time : ℝ) : height time 0 = 0 := by
    have odd := solution.odd time 0 (by constructor <;> linarith [Real.pi_pos] : (0 : ℝ) ∈ labels)
    rw [neg_zero] at odd; linarith
  refine ⟨FoldedBufferedEnergyMass.energySq_nonneg buffer paramPos.le height, ?_⟩
  intro epsilon epsPos
  have radial := radial_energy_approximation paramPos decay tube cylinder caps buffer solution.smoothHeight gate
  obtain ⟨index, indexLe⟩ := (radial.2.eventually (gt_mem_nhds (sq_pos_of_pos epsPos))).exists
  have angular := angular_energy_approximation paramPos decay tube cylinder caps buffer solution.smoothHeight
    solution.continuousHeight zero gate index (radial.1 index)
  obtain ⟨other, otherLe⟩ := (angular.eventually (gt_mem_nhds indexLe)).exists
  exact ⟨⟨_, cut_test index other solution.smoothHeight⟩, (Real.sqrt_lt' epsPos).2 otherLe⟩

end Cartan.FoldedGateTestApproximation
