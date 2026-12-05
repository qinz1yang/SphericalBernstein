import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedContactTestIntegral
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Set Real MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedBracketingDensity

open SharpContinuation Folded FoldedChamberHessianFiber FoldedBracketingCoefficients
open MovingWindowForms CylinderTailWeight

abbrev chamber := Ioo (0 : ℝ) (π / 6)

def density (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (time label : ℝ) :=
  (3 * cos (3 * label)) * massRatio (measureSlice (sectionSlice sectionMap) param time label) *
    (height time label ^ 2 + slopeSq param sectionMap height time label)

def sliceIntegral (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (time : ℝ) :=
  ∫ label in chamber, density param sectionMap height time label

theorem cos_positive {label : ℝ} (hl : label ∈ chamber) : 0 < cos (3 * label) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hl.1, pi_pos],by linarith [hl.2]⟩

theorem interval_eq (field : ℝ → ℝ) : (∫ label in (0 : ℝ)..(π / 6), field label) = ∫ label in chamber, field label := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 6), integral_Ioc_eq_integral_Ioo]

theorem energy_eq (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) :
    energySq param sectionMap height = ∫ time, radialMass param time * sliceIntegral param sectionMap height time := by
  apply integral_congr_ae
  filter_upwards [] with time
  unfold sliceIntegral
  rw [← interval_eq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro label _
  dsimp only [density, massRatio, radialMass]
  ring

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ}

theorem slope_nonnegative (time label : ℝ) : 0 ≤ slopeSq param sectionMap height time label := by
  unfold slopeSq; positivity

theorem partial_sq (geometry : Bounds param sectionMap) (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    derivAxis 1 height time label ^ 2 ≤ slopeSq param sectionMap height time label *
      (measureSlice (sectionSlice sectionMap) param time label).length ^ 2 := by
  let sl := measureSlice (sectionSlice sectionMap) param time label
  have lp : 0 < sl.length := (geometry.regular.2 time label hl).2.1
  apply (div_le_iff₀ (sq_pos_of_pos lp)).mp
  exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by positivity))

theorem partial_bound (geometry : Bounds param sectionMap) (jet : ClosedJet param sectionMap height)
    (time : ℝ) {label : ℝ} (hl : label ∈ chamber) : |derivAxis 1 height time label| ≤ 2 := by
  have a := partial_sq (height := height) geometry time hl
  have b := (Real.sqrt_le_iff.mp (jet.2 time label hl)).2
  have c := (geometry.slice time label hl).1
  have lp : 0 ≤ (measureSlice (sectionSlice sectionMap) param time label).length := norm_nonneg _
  have d := (sq_le_sq₀ lp (by norm_num : 0 ≤ (9 : ℝ))).2 c
  apply abs_le_of_sq_le_sq _ (by norm_num)
  exact a.trans ((mul_le_mul b d (sq_nonneg _) (by positivity)).trans (by norm_num))

theorem density_bounds (geometry : Bounds param sectionMap) (jet : ClosedJet param sectionMap height)
    (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    0 ≤ density param sectionMap height time label ∧ density param sectionMap height time label ≤ 3000 ∧
      derivAxis 1 height time label ^ 2 * (3 * cos (3 * label)) ≤ (101 / 10) * density param sectionMap height time label := by
  let points := sectionSlice sectionMap
  let sl := measureSlice points param time label
  let value := height time label
  let slope := slopeSq param sectionMap height time label
  let weight := 3 * cos (3 * label)
  have weightPos : 0 < weight := mul_pos (by norm_num) (cos_positive hl)
  obtain ⟨hunit, hlen, hgaps⟩ := geometry.regular.2 time label hl
  change 0 < sl.length at hlen
  obtain ⟨leLen,leSpeed,leRatio⟩ := geometry.slice time label hl
  have gapsPos : 0 < ∏ idx, sliceGap (points time label) idx := Finset.prod_pos fun idx _ => hgaps idx
  have gapsLe : ∏ idx, sliceGap (points time label) idx ≤ 27 := calc
    _ ≤ ∏ _ : Fin 3, (3 : ℝ) := Finset.prod_le_prod₀ (fun idx _ => (hgaps idx).le) fun idx _ => by
      simpa [points, hunit] using (le_abs_self _).trans (FoldedOrbitGapForms.gap_abs_le (sectionSlice sectionMap time label) idx)
    _ = _ := by norm_num
  have jacPos : 0 < sl.jac := div_pos (mul_pos hlen gapsPos) (cos_positive hl)
  have mpos : 0 ≤ massRatio sl := mul_nonneg jacPos.le (sqrt_nonneg _)
  have normPos : 0 ≤ slope := slope_nonnegative time label
  have valPos : 0 ≤ value ^ 2 + slope := add_nonneg (sq_nonneg _) normPos
  have slopeLe := (Real.sqrt_le_iff.mp (jet.2 time label hl)).2
  have valLe := jet.1 time label ⟨by linarith [hl.1,pi_pos],hl.2.le⟩
  have vSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 23)).2 valLe
  rw [sq_abs] at vSq
  have sumLe : value ^ 2 + slope ≤ 2 := by dsimp only [value,slope]; linarith only [vSq,slopeLe]
  have weighted : weight * massRatio sl = 3 * (sl.length * ∏ idx, sliceGap (points time label) idx) * √(1 + sl.speed ^ 2) := by
    have cancel : cos (3 * label) * sl.jac = sl.length * ∏ idx, sliceGap (points time label) idx := by
      change _ * (_ / cos (3 * label)) = _
      field_simp [(cos_positive hl).ne'] <;> rfl
    dsimp only [weight,massRatio]
    rw [← cancel]; ring
  change 0 ≤ weight * massRatio sl * (value ^ 2 + slope) ∧ _ ∧ _
  refine ⟨mul_nonneg (mul_nonneg weightPos.le mpos) valPos, ?_, ?_⟩
  · change weight * massRatio sl * (value ^ 2 + slope) ≤ _
    rw [weighted]
    calc
      _ ≤ 3 * ((9 : ℝ) * 27) * 2 * 2 := by gcongr
      _ ≤ _ := by norm_num
  · have first := partial_sq (height := height) geometry time hl
    have comp : derivAxis 1 height time label ^ 2 ≤ (101 / 10) * massRatio sl * (value ^ 2 + slope) := calc
      _ ≤ slope * sl.length ^ 2 := first
      _ ≤ slope * ((101 / 10) * massRatio sl) := mul_le_mul_of_nonneg_left leRatio normPos
      _ ≤ _ := by nlinarith only [mul_nonneg mpos (sq_nonneg value)]
    change _ * weight ≤ (101 / 10) * (weight * massRatio sl * (value ^ 2 + slope))
    linarith only [mul_le_mul_of_nonneg_right comp weightPos.le]

theorem density_cont {time label : ℝ} (positive : 0 < param) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth height) (hl : label ∈ chamber) :
    ContinuousAt (Function.uncurry (density param sectionMap height)) (time,label) := by
  let site := (time,label)
  let sl := fun arg : ℝ × ℝ => measureSlice (sectionSlice sectionMap) param arg.1 arg.2
  have hs : site ∈ FoldedContactTestIntegral.strip := ⟨mem_univ _,hl⟩
  have h := FoldedContactTestIntegral.continuous_slice positive.le geometry.regular hs
  have field : ContDiffAt ℝ 1 (Function.uncurry height) site :=
    ((smooth site hs).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs)).of_le (by simp)
  have axis (idx : Fin 2) := (CylinderInteriorPartialJets.axis_regular (order := 0) idx field).continuousAt
  have rate := (rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
  have lengthPos : 0 < (sl site).length := (geometry.regular.2 time label hl).2.1
  have ts := ((rate.mul (axis 0)).sub (h.drift.mul (axis 1))).pow 2
  have den := (continuousAt_const (y := (1 : ℝ))).add (h.speed.pow 2)
  have contSlope := (ts.div den (by positivity : (1 : ℝ) + (sl site).speed ^ 2 ≠ 0)).add
    (((axis 1).pow 2).div (h.length.pow 2) (pow_ne_zero 2 lengthPos.ne'))
  have trig : Continuous (fun arg : ℝ × ℝ => 3 * cos (3 * arg.2)) := by fun_prop
  exact (trig.continuousAt.mul (h.jac.mul den.sqrt)).mul ((field.continuousAt.pow 2).add contSlope)

theorem section_cont (positive : 0 < param) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth height) (time : ℝ) : ContinuousOn (density param sectionMap height time) chamber :=
  fun _ hl => ((density_cont positive geometry smooth hl).comp (Continuous.prodMk_right time).continuousAt).continuousWithinAt

theorem section_integrable (positive : 0 < param) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth height) (jet : ClosedJet param sectionMap height) (time : ℝ) :
    IntervalIntegrable (density param sectionMap height time) volume 0 (π / 6) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 6), integrableOn_Ioc_iff_integrableOn_Ioo]
  apply (integrableOn_const (measure_Ioo_lt_top.ne) (C := (3000 : ℝ))).mono'
    ((section_cont positive geometry smooth time).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with label hl
  obtain ⟨lo,hi,_⟩ := density_bounds geometry jet time hl
  simpa only [Real.norm_of_nonneg lo] using hi

set_option maxHeartbeats 800000 in
theorem total_integrable (positive : 0 < param) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth height) (jet : ClosedJet param sectionMap height) (massInt : Integrable (radialMass param)) :
    Integrable (fun time => radialMass param time * sliceIntegral param sectionMap height time) := by
  have normBound (time : ℝ) : ∀ᵐ label ∂volume.restrict chamber, ‖density param sectionMap height time label‖ ≤ 3000 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with label hl
    obtain ⟨lo,hi,_⟩ := density_bounds geometry jet time hl
    simpa only [Real.norm_of_nonneg lo] using hi
  have cont : Continuous (sliceIntegral param sectionMap height) := by
    apply continuous_of_dominated (F := density param sectionMap height) (μ := volume.restrict chamber) (bound := fun _ => 3000)
      (fun time => (section_cont positive geometry smooth time).aestronglyMeasurable measurableSet_Ioo) normBound
      (integrableOn_const measure_Ioo_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with label hl
    exact continuous_iff_continuousAt.mpr fun time => (density_cont (time := time) positive geometry smooth hl).comp
      (f := fun radial : ℝ => (radial,label)) (Continuous.prodMk_left label).continuousAt
  apply (massInt.mul_const (3000 * volume.real chamber)).mono' ((mass_continuous positive.le).mul cont).aestronglyMeasurable
  filter_upwards [] with time
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (mass_nonneg positive.le time)]
  exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae measure_Ioo_lt_top (normBound time)) (mass_nonneg positive.le time)

theorem slice_nonneg (geometry : Bounds param sectionMap) (jet : ClosedJet param sectionMap height) (time : ℝ) :
    0 ≤ sliceIntegral param sectionMap height time :=
  setIntegral_nonneg measurableSet_Ioo (fun _ hl => (density_bounds geometry jet time hl).1)

end Cartan.FoldedBracketingDensity
