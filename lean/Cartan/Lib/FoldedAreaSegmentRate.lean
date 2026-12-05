import Cartan.Lib.FoldedEnergyTestRealization

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Cartan.FoldedAreaSegmentRate

open Folded SharpContinuation FoldedEnergyTesting FoldedContactWeakVariation FoldedCenterPreparation
open FoldedGatedEnergyIntegrability FoldedPrescribedVolumePairing FoldedEnergyJetSpace FoldedAreaJetVariations FoldedEnergyTestRealization

variable {moving : MovingData} {param : ℝ} {rows : BandRows}

def budget : ℝ := 791 / 2 ^ 23 + 351 / 120000

theorem scaled_smooth {height : Field ℝ} (smooth : ChamberSmooth height) (scale : ℝ) : ChamberSmooth (scale • height) :=
  contDiffOn_const.mul smooth

theorem scaled_joint (chart : Prepared moving param rows) {height : Field ℝ} (gate : ClosedJet param (roundSection moving rows) height)
    {scale : ℝ} (hs : scale ∈ Icc (-2 : ℝ) 2) {site : Site} (inside : site ∈ chamber) :
    ContDiffAt ℝ ∞ (lagrangian moving param rows) (site,jetAt (scale • height) site) := by
  apply chart.joint inside
  change |scale * height site.1 site.2| ≤ _
  rw [abs_mul]
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos],inside.2.2.le⟩
  exact (mul_le_mul (abs_le.mpr hs) (gate.1 site.1 site.2 valid) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem firstVariation_hasDerivAt (chart : Prepared moving param rows) {height : Field ℝ} (smooth : ChamberSmooth height)
    (gate : ClosedJet param (roundSection moving rows) height) (test : chamberTests) {scale : ℝ} (hs : scale ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun coeff : ℝ => firstVariation param (roundSection moving rows) (coeff • height) test)
      (mixed param (roundSection moving rows) (scale • height) height (testField test)) scale := by
  let lag := lagrangian moving param rows
  let times := Icc (-2 : ℝ) 2
  let support := tsupport test.val
  let pos := fun arg : ℝ × Site => (arg.2,arg.1 • jetAt height arg.2)
  let direction := fun site : Site => ((0 : Site),jetAt height site)
  let probe := fun site : Site => ((0 : Site),jetAt (testField test) site)
  let first := fun arg : ℝ × Site => 3 * fderiv ℝ lag (pos arg) (probe arg.2)
  let second := fun arg : ℝ × Site => 3 * (fderiv ℝ (fderiv ℝ lag) (pos arg) (direction arg.2)) (probe arg.2)
  have cone : times ∈ 𝓝 scale := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have subset := (CylinderChamberDensity.test_properties test).2.2
  have reg {arg : ℝ × Site} (mem : arg ∈ times ×ˢ support) : ContDiffAt ℝ ∞ lag (pos arg) := by
    simpa only [pos, jet_smul] using scaled_joint chart gate mem.1 (subset mem.2)
  have lift {arg : ℝ × Site} (mem : arg ∈ times ×ˢ support) : ContDiffAt ℝ ∞ pos arg :=
    contDiffAt_snd.prodMk (contDiffAt_fst.smul ((jet_regular smooth (subset mem.2)).comp arg contDiffAt_snd))
  have rateDir {arg : ℝ × Site} (mem : arg ∈ times ×ˢ support) : ContDiffAt ℝ ∞ (fun arg : ℝ × Site => direction arg.2) arg :=
    contDiffAt_const.prodMk ((jet_regular smooth (subset mem.2)).comp arg contDiffAt_snd)
  have rateTest {arg : ℝ × Site} (mem : arg ∈ times ×ˢ support) : ContDiffAt ℝ ∞ (fun arg : ℝ × Site => probe arg.2) arg :=
    contDiffAt_const.prodMk ((jet_regular (test_smooth test) (subset mem.2)).comp arg contDiffAt_snd)
  have firstCont : ContinuousOn first (times ×ˢ support) := fun arg mem =>
    (contDiffAt_const.mul ((((reg mem).fderiv_right (m := ∞) (by simp)).comp arg (lift mem)).clm_apply (rateTest mem))).continuousAt.continuousWithinAt
  have secondCont : ContinuousOn second (times ×ˢ support) := fun arg mem =>
    (contDiffAt_const.mul ((((((reg mem).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp arg (lift mem)).clm_apply
      (rateDir mem)).clm_apply (rateTest mem))).continuousAt.continuousWithinAt
  have derivative (coeff : ℝ) (inTime : coeff ∈ times) (site : Site) (inSupport : site ∈ support) :
      HasDerivAt (fun step => first (step,site)) (second (coeff,site)) coeff := by
    have joint : ContDiffAt ℝ ∞ lag (site,(0 : Jet) + coeff • jetAt height site) := by simpa only [zero_add] using reg (arg := (coeff,site)) ⟨inTime,inSupport⟩
    simpa only [first, second, pos, probe, direction, FoldedAreaJetVariations.gradient, curvature, zero_add] using
      (curvature_ray (right := jetAt (testField test) site) joint).const_mul 3
  have variation := Variation.hasDerivAt_setIntegral_compact (measure := volume) isCompact_Icc (CylinderChamberDensity.test_properties test).2.1
    cone firstCont secondCont derivative
  have equality (coeff : ℝ) (inTime : coeff ∈ times) : firstVariation param (roundSection moving rows) (coeff • height) test =
      ∫ site in support, first (coeff,site) := by
    rw [first_integral (scaled_smooth smooth coeff) (fun _ hm => scaled_joint chart gate inTime hm)]
    apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
    intro site _; simp only [testGradient, first, pos, probe, FoldedAreaJetVariations.gradient, jet_smul]; rfl
  have mass := (mixed_integral (scaled_smooth smooth scale) smooth
    (fun _ hm => scaled_joint chart gate (mem_of_mem_nhds cone) hm) test).2
  have dv : mixed param (roundSection moving rows) (scale • height) height (testField test) = ∫ site in support, second (scale,site) := by
    apply mass.trans
    apply setIntegral_congr_fun (isClosed_tsupport _).measurableSet
    intro site _; simp only [mixedDensity, curvature, second, pos, direction, probe, jet_smul]; rfl
  apply variation.congr_deriv dv.symm |>.congr_of_eventuallyEq
  filter_upwards [cone] with coeff member using equality coeff member

theorem center_eq_mixed (chart : Prepared moving param rows) {height : Field ℝ} (smooth : ChamberSmooth height)
    (gate : ClosedJet param (roundSection moving rows) height) (test : chamberTests) :
    centerPairing param (roundSection moving rows) height test = mixed param (roundSection moving rows) 0 height (testField test) := by
  simpa only [zero_smul, centerPairing] using (firstVariation_hasDerivAt chart smooth gate test (scale := 0) ⟨le_rfl,zero_le_one⟩).deriv

private theorem upper_remainder {field rate : ℝ → ℝ} {size : ℝ}
    (diff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt field (rate t) t)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, rate t - rate 0 ≤ t * size) : field 1 - field 0 - rate 0 ≤ size / 2 := by
  let remainder := fun t : ℝ => field t - field 0 - t * rate 0
  let barrier := fun t : ℝ => t ^ 2 * size / 2
  have remDiff (t : ℝ) (mem : t ∈ Icc (0 : ℝ) 1) : HasDerivAt remainder (rate t - rate 0) t := by
    simpa only [remainder, one_mul, Pi.sub_def, id_eq] using ((diff t mem).sub_const (field 0)).sub ((hasDerivAt_id t).mul_const (rate 0))
  have barDiff (t : ℝ) : HasDerivAt barrier (t * size) t := by
    convert! (((hasDerivAt_pow 2 t).mul_const size).div_const 2) using 1 <;> norm_num <;> ring
  have est := image_le_of_deriv_right_le_deriv_boundary (fun t ht => (remDiff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (remDiff t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (by simp [remainder, barrier] : remainder 0 ≤ barrier 0)
    (fun t _ => (barDiff t).continuousAt.continuousWithinAt) (fun t _ => (barDiff t).hasDerivWithinAt)
    (fun t ht => bound t ⟨ht.1,ht.2.le⟩) (x := 1) ⟨zero_le_one,le_rfl⟩
  simpa [remainder,barrier] using est

theorem half_segment_bound {field rate : ℝ → ℝ} {size : ℝ}
    (diff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt field (rate t) t)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, |rate t - rate 0| ≤ t * size) : |field 1 - field 0 - rate 0| ≤ size / 2 := by
  have upper := upper_remainder diff (fun t ht => (abs_le.mp (bound t ht)).2)
  have lower := upper_remainder (field := fun t => -field t) (rate := fun t => -rate t) (size := size) (fun t ht => (diff t ht).neg)
    (fun t ht => by linarith only [(abs_le.mp (bound t ht)).1])
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

end Cartan.FoldedAreaSegmentRate
