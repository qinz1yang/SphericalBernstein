import Cartan.Lib.FoldedGatedEnergyIntegrability
import Cartan.Lib.ChamberTrialCutoff

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.FoldedRadialEnergyCutoff

open Folded SharpContinuation FoldedGatedEnergyIntegrability FoldedPrescribedVolumePairing FoldedCenterPreparation

def mask (index : ℕ) (time : ℝ) :=
  Real.smoothTransition (index + 1 - time) * Real.smoothTransition (index + 1 + time)

theorem mask_smooth (index : ℕ) : ContDiff ℝ ∞ (mask index) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem mask_mem (index : ℕ) (time : ℝ) : mask index time ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem mask_zero {index : ℕ} {time : ℝ} (outside : (index : ℝ) + 1 ≤ |time|) : mask index time = 0 := by
  rcases le_abs.mp outside with low | high
  · rw [mask, Real.smoothTransition.zero_of_nonpos (by linarith : (index : ℝ) + 1 - time ≤ 0), zero_mul]
  · rw [mask, Real.smoothTransition.zero_of_nonpos (by linarith : (index : ℝ) + 1 + time ≤ 0), mul_zero]

theorem mask_eventually_one (time : ℝ) : ∀ᶠ index : ℕ in atTop, mask index =ᶠ[𝓝 time] fun _ => 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop |time|] with index large
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds large)] with arg near
  have both := abs_lt.mp near
  rw [mask, Real.smoothTransition.one_of_one_le (x := (index : ℝ) + 1 - arg) (by linarith),
    Real.smoothTransition.one_of_one_le (x := (index : ℝ) + 1 + arg) (by linarith), one_mul]

theorem mask_deriv_bound : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ index time, |deriv (mask index) time| ≤ bound := by
  obtain ⟨gain, positive, control⟩ := ChamberTrialCutoff.exists_transition_bound
  refine ⟨gain + gain, add_nonneg positive positive, ?_⟩
  intro index time
  let left := (index : ℝ) + 1 - time
  let right := (index : ℝ) + 1 + time
  have smooth (value : ℝ) := (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero value).hasDerivAt
  have derLeft := (smooth left).comp time ((hasDerivAt_const time ((index : ℝ) + 1)).sub (hasDerivAt_id time))
  have derRight := (smooth right).comp time ((hasDerivAt_const time ((index : ℝ) + 1)).add (hasDerivAt_id time))
  rw [show deriv (mask index) time = _ from (derLeft.mul derRight).deriv]
  apply (abs_add_le ..).trans
  simp only [abs_mul, zero_sub, abs_neg, abs_one, zero_add, mul_one, Function.comp_apply,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (control _))
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (control _))

theorem weight_rate_integrable {param : ℝ} (positive : 0 < param) (decay : 2 < 3 / param) :
    Integrable (fun time => timeWeight param time * timeRate param time ^ 2) := by
  have left := FoldedLogEnergyTails.integrable_weighted_exp (rate := -2) positive (by linarith) (by norm_num)
  apply ((FoldedLogEnergyTails.integrable_weight positive).add (left.const_mul param)).congr
  filter_upwards with time
  rw [timeRate, Real.sq_sqrt (by positivity), div_eq_mul_inv, ← Real.exp_neg]
  simp only [Pi.add_apply, neg_mul]; ring

theorem axis_hasDerivAt {field : Field ℝ} {site : ℝ × ℝ}
    (smooth : DifferentiableAt ℝ (Function.uncurry field) site) :
    HasDerivAt (fun time => field time site.2) (derivAxis 0 field site.1 site.2) site.1 ∧
    HasDerivAt (field site.1) (derivAxis 1 field site.1 site.2) site.2 := by
  constructor
  · have line := (hasDerivAt_id site.1).prodMk (hasDerivAt_const site.1 site.2)
    have along := smooth.hasFDerivAt.comp_hasDerivAt site.1 line
    exact along.differentiableAt.hasDerivAt
  · have line := (hasDerivAt_const site.2 site.1).prodMk (hasDerivAt_id site.2)
    have along := smooth.hasFDerivAt.comp_hasDerivAt site.2 line
    exact along.differentiableAt.hasDerivAt

private theorem square_sum (left right : ℝ) : (left + right) ^ 2 ≤ 2 * (left ^ 2 + right ^ 2) := by
  nlinarith only [sq_nonneg (left - right)]

theorem product_slope {param : ℝ} {sectionMap : Field (Vec 4)} {first second : Field ℝ} {site : ℝ × ℝ}
    (firstDiff : DifferentiableAt ℝ (Function.uncurry first) site)
    (secondDiff : DifferentiableAt ℝ (Function.uncurry second) site) :
    slopeSq param sectionMap (first * second) site.1 site.2 ≤
      2 * (first site.1 site.2 ^ 2 * slopeSq param sectionMap second site.1 site.2 +
        second site.1 site.2 ^ 2 * slopeSq param sectionMap first site.1 site.2) := by
  let slice := measureSlice (sectionSlice sectionMap) param site.1 site.2
  let rate := timeRate param site.1
  let radial := fun field : Field ℝ => derivAxis 0 field site.1 site.2
  let angular := fun field : Field ℝ => derivAxis 1 field site.1 site.2
  let value := fun field : Field ℝ => field site.1 site.2
  let along := fun field : Field ℝ => rate * radial field - slice.drift * angular field
  have firstDer := axis_hasDerivAt firstDiff
  have secondDer := axis_hasDerivAt secondDiff
  have radialEq : radial (first * second) = radial first * value second + value first * radial second :=
    (firstDer.1.mul secondDer.1).deriv
  have angularEq : angular (first * second) = angular first * value second + value first * angular second :=
    (firstDer.2.mul secondDer.2).deriv
  have alongEq : along (first * second) = value second * along first + value first * along second := by
    dsimp only [along]; rw [radialEq, angularEq]; ring
  have timeBound := div_le_div_of_nonneg_right (square_sum (value second * along first) (value first * along second))
    (show 0 ≤ 1 + slice.speed ^ 2 by positivity)
  have angleBound := div_le_div_of_nonneg_right (square_sum (angular first * value second) (value first * angular second))
    (sq_nonneg slice.length)
  change along (first * second) ^ 2 / (1 + slice.speed ^ 2) + angular (first * second) ^ 2 / slice.length ^ 2 ≤
    2 * (value first ^ 2 * (along second ^ 2 / (1 + slice.speed ^ 2) + angular second ^ 2 / slice.length ^ 2) +
      value second ^ 2 * (along first ^ 2 / (1 + slice.speed ^ 2) + angular first ^ 2 / slice.length ^ 2))
  rw [alongEq, angularEq]
  exact (add_le_add timeBound angleBound).trans_eq (by ring)

def trimmed (index : ℕ) (height : Field ℝ) : Field ℝ := fun time label => mask index time * height time label

private theorem trimError_eq (index : ℕ) (height : Field ℝ) : height - trimmed index height =
    (fun time _ => 1 - mask index time) * height := by
  funext time label
  change height time label - mask index time * height time label = (1 - mask index time) * height time label
  ring

theorem radial_energy_approximation {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (decay : 2 < 3 / param) (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection moving rows) height) :
    (∀ index, Integrable (energyDensity param (roundSection moving rows) (height - trimmed index height)) stripMeasure) ∧
      Tendsto (fun index => energySq param (roundSection moving rows) (height - trimmed index height)) atTop (𝓝 0) := by
  let sectionMap := roundSection moving rows
  let error := fun index => energyDensity param sectionMap (height - trimmed index height)
  let original := energyDensity param sectionMap height
  have origFinite := gated_integrable positive tube cylinder caps buffer smooth gate
  obtain ⟨gain, gainNonneg, control⟩ := mask_deriv_bound
  obtain ⟨massBound, boundNonneg, massControl⟩ := FoldedPreparedMassControl.mass_le_weight positive.le tube cylinder caps buffer
  let major := fun site : ℝ × ℝ => 2 * original site + 2 * massBound * gain ^ 2 *
    (timeWeight param site.1 * timeRate param site.1 ^ 2)
  let angles := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (Real.pi / 6))
  have : IsFiniteMeasure angles := ⟨by simp [angles]⟩
  have finite : Integrable major stripMeasure := (origFinite.const_mul 2).add
    (((weight_rate_integrable positive decay).const_mul (2 * massBound * gain ^ 2)).comp_fst angles)
  have domain : IsOpen chamber := isOpen_univ.prod isOpen_Ioo
  have meas (index : ℕ) : AEStronglyMeasurable (error index) stripMeasure := by
    rw [stripMeasure_eq]
    apply ContinuousOn.aestronglyMeasurable _ domain.measurableSet
    apply density_continuousOn positive.le tube (fun band => (caps band).1) buffer
    exact smooth.sub (((mask_smooth index).comp contDiff_fst).contDiffOn.mul smooth)
  have bound (index : ℕ) : ∀ᵐ site ∂stripMeasure, ‖error index site‖ ≤ major site := by
    filter_upwards [ae_interior] with site inside
    let factor : Field ℝ := fun time _ => 1 - mask index time
    have factorReg : ContDiff ℝ ∞ (Function.uncurry factor) := contDiff_const.sub ((mask_smooth index).comp contDiff_fst)
    have heightDiff := ((smooth site ⟨mem_univ _, inside⟩).contDiffAt (domain.mem_nhds ⟨mem_univ _, inside⟩)).differentiableAt (by simp)
    have product := product_slope (param := param) (sectionMap := sectionMap)
      (factorReg.differentiable (by simp) site) heightDiff
    have valid : site.2 ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
    have hsq : height site.1 site.2 ^ 2 ≤ 1 := by
      have small := gate.1 site.1 site.2 valid
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (small.trans (by norm_num : (1 / 2 ^ 23 : ℝ) ≤ 1)) 2
    have range := mask_mem index site.1
    have fsq : factor site.1 site.2 ^ 2 ≤ 1 := by
      change (1 - mask index site.1) ^ 2 ≤ 1
      nlinarith [range.1, range.2, mul_nonneg range.1 (sub_nonneg.mpr range.2)]
    have dfactor : derivAxis 0 factor site.1 site.2 = -deriv (mask index) site.1 := by
      change deriv (fun time : ℝ => 1 - mask index time) site.1 = _
      rw [deriv_const_sub]
    have noAngle : derivAxis 1 factor site.1 site.2 = 0 := deriv_const _ _
    have fslope : slopeSq param sectionMap factor site.1 site.2 ≤ timeRate param site.1 ^ 2 * gain ^ 2 := by
      unfold slopeSq
      rw [dfactor, noAngle]
      simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, mul_neg, neg_sq, mul_pow]
      exact (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (control index site.1)).1 (abs_le.mp (control index site.1)).2) (sq_nonneg _))
    have sPos := FoldedBufferedEnergyMass.slopeSq_nonneg param sectionMap height site.1 site.2
    have fPos := FoldedBufferedEnergyMass.slopeSq_nonneg param sectionMap factor site.1 site.2
    have upper := add_le_add (mul_le_of_le_one_left sPos fsq) ((mul_le_of_le_one_left fPos hsq).trans fslope)
    have mPos : 0 ≤ mass param sectionMap site := mul_nonneg (sliceMass_nonneg positive.le buffer inside) (Real.sqrt_nonneg _)
    have ePos : 0 ≤ error index site := mul_nonneg mPos (add_nonneg (sq_nonneg _) (FoldedBufferedEnergyMass.slopeSq_nonneg ..))
    rw [Real.norm_eq_abs, abs_of_nonneg ePos]
    change energyDensity param sectionMap (height - trimmed index height) site ≤ major site
    rw [trimError_eq]
    change mass param sectionMap site * ((factor site.1 site.2 * height site.1 site.2) ^ 2 +
      slopeSq param sectionMap (factor * height) site.1 site.2) ≤ _
    rw [mul_pow]
    calc
      _ ≤ mass param sectionMap site * (height site.1 site.2 ^ 2 + 2 * (slopeSq param sectionMap height site.1 site.2 +
          timeRate param site.1 ^ 2 * gain ^ 2)) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (sq_nonneg _) fsq) (product.trans (mul_le_mul_of_nonneg_left upper (by norm_num)))) mPos
      _ ≤ _ := by
        change _ ≤ 2 * (mass param sectionMap site * (height site.1 site.2 ^ 2 + slopeSq param sectionMap height site.1 site.2)) + _
        nlinarith only [mul_nonneg mPos (sq_nonneg (height site.1 site.2)),
          mul_le_mul_of_nonneg_right (massControl site inside) (mul_nonneg (sq_nonneg (timeRate param site.1)) (sq_nonneg gain))]
  have limit : ∀ᵐ site ∂stripMeasure, Tendsto (fun index => error index site) atTop (𝓝 0) := by
    filter_upwards with site
    apply tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    filter_upwards [mask_eventually_one site.1] with index flat
    have radius : (fun time => (height - trimmed index height) time site.2) =ᶠ[𝓝 site.1] (fun _ => 0) :=
      flat.mono fun time equal => by simp [trimmed, equal]
    have angle : (height - trimmed index height) site.1 = fun _ => 0 := by
      funext label; simp [trimmed, flat.eq_of_nhds]
    change energyDensity param sectionMap (height - trimmed index height) site = 0
    simp only [energyDensity, slopeSq, derivAxis, ↓reduceIte, Fin.isValue, one_ne_zero,
      angle, radius.deriv_eq, deriv_const, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
  have converges := tendsto_integral_of_dominated_convergence major meas finite bound (f := fun _ => (0 : ℝ)) limit
  rw [integral_zero] at converges
  exact ⟨fun index => finite.mono' (meas index) (bound index),
    converges.congr fun index => (energySq_eq_integral (finite.mono' (meas index) (bound index))).symm⟩

end Cartan.FoldedRadialEnergyCutoff
