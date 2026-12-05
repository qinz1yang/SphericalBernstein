import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingAngular
import Cartan.Lib.FoldedMeridianWall

noncomputable section

open Set Real Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedTestClosureGeometry

open Folded SharpContinuation FoldedBracketingCoefficients FoldedBracketingDensity FoldedChamberHessianFiber

abbrev edge : ℝ := π / 6

def weight (param : ℝ) (sectionMap : Field (Vec 4)) (time label : ℝ) :=
  3 * cos (3 * label) * massRatio (measureSlice (sectionSlice sectionMap) param time label)

def angleCoeff (param : ℝ) (sectionMap : Field (Vec 4)) (time label : ℝ) :=
  let sl := measureSlice (sectionSlice sectionMap) param time label
  sl.drift ^ 2 + (sl.length ^ 2)⁻¹

structure WallRegular (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  smooth : ∀ site : ℝ × ℝ, site.2 ∈ Icc 0 edge → ContDiffAt ℝ 2 (Function.uncurry (sectionSlice sectionMap)) site
  length : ∀ time label, label ∈ Icc 0 edge → 0 < (measureSlice (sectionSlice sectionMap) param time label).length
  wall : ∀ time, sliceGap (sectionSlice sectionMap time edge) 2 = 0

theorem prepared {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) :
    FineCenters data dim (fun rows _ => WallRegular (parameter dim) (roundSection data rows)) := by
  obtain ⟨cutoff, pos, good⟩ := FoldedHessianMeridianUniform.rows_good (parameters dimension).1.le tube zero_lt_one
  refine ⟨cutoff, pos, ?_⟩
  intro rows force ready
  have sites := good rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩)
    (fun band => (ready.1 band).2.2)
  have widen {label : ℝ} (hl : label ∈ Icc 0 edge) : label ∈ FoldedSquareTube.labels :=
    ⟨by linarith [hl.1, pi_pos], hl.2⟩
  exact ⟨fun site hs => (sites site (widen hs)).1,
    fun time label hl => (sites (time,label) (widen hl)).2.2.1,
    fun time => FoldedMeridianWall.round_gap_wall data rows (sectionBeta _ time edge)⟩

variable {param : ℝ} {sectionMap : Field (Vec 4)}

theorem weight_eq (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    let sl := measureSlice (sectionSlice sectionMap) param time label
    weight param sectionMap time label = 3 * sl.length *
      (∏ idx, sliceGap (sectionSlice sectionMap time label) idx) * √(1 + sl.speed ^ 2) := by
  let sl := measureSlice (sectionSlice sectionMap) param time label
  have cancel : cos (3 * label) * sl.jac = sl.length * ∏ idx, sliceGap (sectionSlice sectionMap time label) idx := by
    change _ * (_ / cos (3 * label)) = _
    exact mul_div_cancel₀ _ (cos_positive hl).ne'
  change 3 * _ * (sl.jac * _) = 3 * sl.length * _ * _
  linear_combination 3 * √(1 + sl.speed ^ 2) * cancel

theorem weight_bounds (geometry : Bounds param sectionMap) (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    0 ≤ weight param sectionMap time label ∧ weight param sectionMap time label ≤ 1500 := by
  obtain ⟨unit, len, gaps⟩ := geometry.regular.2 time label hl
  obtain ⟨leLen, leSpeed, _⟩ := geometry.slice time label hl
  have prodPos := Finset.prod_nonneg (s := Finset.univ) (fun idx _ => (gaps idx).le)
  have prodLe : ∏ idx, sliceGap (sectionSlice sectionMap time label) idx ≤ 27 := calc
    _ ≤ ∏ _ : Fin 3, (3 : ℝ) := Finset.prod_le_prod₀ (fun idx _ => (gaps idx).le) fun idx _ => by
      simpa [unit] using (le_abs_self _).trans (FoldedOrbitGapForms.gap_abs_le (sectionSlice sectionMap time label) idx)
    _ = _ := by norm_num
  rw [weight_eq time hl]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * (9 : ℝ) * 27 * 2 := by gcongr
    _ ≤ _ := by norm_num

theorem focal_weight (geometry : Bounds param sectionMap) (regular : WallRegular param sectionMap)
    (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    weight param sectionMap time label ≤ 14000 * (edge - label) := by
  let points := sectionSlice sectionMap
  have diff (value : ℝ) (hv : value ∈ Icc label edge) :
      HasDerivWithinAt (points time) (derivAxis 1 points time value) (Icc label edge) value :=
    (((regular.smooth (time,value) ⟨hl.1.le.trans hv.1, hv.2⟩).comp value
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  have speed (value : ℝ) (hv : value ∈ Ico label edge) : ‖derivAxis 1 points time value‖ ≤ 9 :=
    (geometry.slice time value ⟨hl.1.trans_le hv.1,hv.2⟩).1
  have dist := norm_image_sub_le_of_norm_deriv_le_segment' diff speed edge (right_mem_Icc.mpr hl.2.le)
  have near := FoldedOrbitGapForms.gap_abs_le (points time label - points time edge) 2
  rw [FoldedOrbitGapForms.gap_sub, regular.wall, sub_zero, norm_sub_rev] at near
  have last : sliceGap (points time label) 2 ≤ 27 * (edge - label) := by linarith [le_abs_self (sliceGap (points time label) 2)]
  obtain ⟨unit, len, gaps⟩ := geometry.regular.2 time label hl
  have gap (idx : Fin 3) : sliceGap (points time label) idx ≤ 3 := by
    simpa [points,unit] using (le_abs_self _).trans (FoldedOrbitGapForms.gap_abs_le (points time label) idx)
  obtain ⟨leLen,leSpeed,_⟩ := geometry.slice time label hl
  have nonneg (idx : Fin 3) : 0 ≤ sliceGap (points time label) idx := (gaps idx).le
  have leProd : (∏ idx, sliceGap (points time label) idx) ≤ (3 * 3) * (27 * (edge - label)) := by
    rw [Fin.prod_univ_three]
    exact mul_le_mul (mul_le_mul (gap 0) (gap 1) (nonneg 1) (by norm_num)) last (nonneg 2) (by norm_num)
  rw [weight_eq time hl]
  calc
    _ ≤ 3 * (9 : ℝ) * ((3 * 3) * (27 * (edge-label))) * 2 := by
      apply mul_le_mul _ leSpeed (sqrt_nonneg _) (by have := sub_nonneg.mpr hl.2.le; positivity)
      exact mul_le_mul (by linarith only [leLen]) leProd (Finset.prod_nonneg fun idx _ => nonneg idx) (by norm_num)
    _ ≤ _ := by nlinarith only [show 0 ≤ edge - label from sub_nonneg.mpr hl.2.le]

theorem seam_value {speed : Field ℝ} (geometry : Bounds param sectionMap) (jet : ClosedJet param sectionMap speed)
    (smooth : ChamberSmooth speed) (cont : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → speed time (-label) = -speed time label)
    (time : ℝ) {label : ℝ} (hl : label ∈ chamber) : |speed time label| ≤ 2 * label := by
  have hzero := odd time 0 (show (0 : ℝ) ∈ labels from ⟨by linarith [pi_pos], by positivity⟩)
  rw [neg_zero] at hzero
  have hcont : ContinuousOn (speed time) (Icc 0 label) :=
    cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun val hv =>
      ⟨mem_univ _, show val ∈ labels from ⟨by linarith [hv.1,pi_pos],hv.2.trans hl.2.le⟩⟩)
  have hdiff : DifferentiableOn ℝ (speed time) (Ioo 0 label) := fun arg ha =>
    (FoldedBracketingAngular.height_deriv smooth time ⟨ha.1,ha.2.trans hl.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨mid, hm, eqn⟩ := exists_deriv_eq_slope (speed time) hl.1 hcont hdiff
  have hb : |deriv (speed time) mid| ≤ 2 := partial_bound geometry jet time ⟨hm.1,hm.2.trans hl.2⟩
  rw [eqn, show speed time 0 = 0 by linarith, sub_zero, sub_zero, abs_div, abs_of_pos hl.1] at hb
  exact (div_le_iff₀ hl.1).mp hb

theorem compact_angle_bound (regular : WallRegular param sectionMap) (slab : Set ℝ) (compact : IsCompact slab) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ time ∈ slab, ∀ label ∈ Icc 0 edge, angleCoeff param sectionMap time label ≤ bound := by
  let points := sectionSlice sectionMap
  let box := slab ×ˢ Icc 0 edge
  have cont : ContinuousOn (Function.uncurry (angleCoeff param sectionMap)) box := by
    intro site hs
    have sm := regular.smooth site hs.2
    have ang := (CylinderInteriorPartialJets.axis_regular (order := 1) 1 sm).continuousAt
    have rad := (CylinderInteriorPartialJets.axis_regular (order := 1) 0 sm).continuousAt
    have len := ang.norm
    have nonzero := pow_ne_zero 2 (regular.length site.1 site.2 hs.2).ne'
    have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
    have drift := ((rate.smul rad).inner ang).div (len.pow 2) nonzero
    exact ((drift.pow 2).add ((len.pow 2).inv₀ nonzero)).continuousWithinAt
  obtain ⟨bound,hb⟩ := (compact.prod isCompact_Icc).exists_bound_of_continuousOn cont
  refine ⟨max bound 0,le_max_right .., fun time ht label hl => ?_⟩
  exact (le_abs_self _).trans ((hb (time,label) ⟨ht,hl⟩).trans (le_max_left ..))

end Cartan.FoldedTestClosureGeometry
