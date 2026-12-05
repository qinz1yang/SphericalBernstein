import Cartan.Lib.AngularForcingDensities
import Cartan.Lib.AngularFrameArea
import Cartan.Lib.NormalTubePatch

noncomputable section

open Set Filter Topology Matrix
open scoped InnerProductSpace Matrix

namespace Cartan.AngularChartIncrement

open Cartan.Round Cartan.Axial Cartan.Angular

variable {dim amb : ℕ}

def move (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) (time : ℝ) (point : Space 7) :=
  angularDisplace normal point (time * speed point)

def increment (scale : ℝ) (deform : Space 7 → Space 7) (chart : Space 5 → Space 7) (base : Space 5) :=
  (weightedElement scale (deform ∘ chart) base - weightedElement scale chart base) / areaElement chart base

theorem weightedElement_congr_germ {left right : Space 5 → Space 7} {base : Space 5}
    (agree : left =ᶠ[𝓝 base] right) (scale : ℝ) : weightedElement scale left base = weightedElement scale right base := by
  have sameMetric : metric left base = metric right base := by
    ext row col; simp only [metric, first, agree.fderiv_eq]
  simp only [weightedElement, agree.self_of_nhds, tangentPart, tangentCoeffs, areaElement, sameMetric, first, agree.fderiv_eq]

theorem gram_det_reframe (frame : Fin dim → Space amb) (change : Square dim) :
    (gram ℝ (reframe frame change)).det = change.det ^ 2 * (gram ℝ frame).det := by
  rw [gram_reframe, det_mul, det_mul, det_transpose]; ring

theorem projection_reframe (frame : Fin dim → Space amb) {change : Square dim}
    (nonzero : change.det ≠ 0) (vec : Space amb) :
    synth (reframe frame change) (coordsOf (reframe frame change) vec) = synth frame (coordsOf frame vec) := by
  have pair : pairings (reframe frame change) vec = changeᵀ *ᵥ pairings frame vec := by
    ext index
    change ⟪synth frame (change.col index), vec⟫_ℝ = _
    rw [synth_inner]; rfl
  have cancel (v : Fin dim → ℝ) : change *ᵥ (change⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonzero), one_mulVec]
  have cancelT (v : Fin dim → ℝ) : changeᵀ⁻¹ *ᵥ (changeᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa using nonzero)), one_mulVec]
  simp only [synth_reframe, coordsOf, pair, gram_reframe, Matrix.mul_inv_rev, ← mulVec_mulVec, cancelT, cancel]

theorem areaElement_reframe {left right : Space dim → Space amb} {source target : Space dim}
    {change : Square dim} (frames : first left source = reframe (first right target) change) :
    areaElement left source = |change.det| * areaElement right target := by
  change Real.sqrt (gram ℝ (first left source)).det = _
  rw [frames, gram_det_reframe, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl

theorem weightedElement_reframe {left right : Space 5 → Space 7} {source target : Space 5}
    {change : Square 5} (frames : first left source = reframe (first right target) change)
    (points : left source = right target) (nonzero : change.det ≠ 0) (scale : ℝ) :
    weightedElement scale left source = |change.det| * weightedElement scale right target := by
  have projection (vec : Space 7) : tangentPart left source vec = tangentPart right target vec := by
    change synth (first left source) (coordsOf (first left source) vec) = _
    rw [frames, projection_reframe _ nonzero]; rfl
  simp only [weightedElement, points, projection, areaElement_reframe frames]; ring

def changeMatrix (transition : Space dim → Space dim) (base : Space dim) : Square dim :=
  fun row col => first transition base col row

theorem first_of_transition {other refChart : Space dim → Space amb} {base : Space dim}
    {transition : Space dim → Space dim} (agree : other =ᶠ[𝓝 base] refChart ∘ transition)
    (hc : DifferentiableAt ℝ transition base) (hr : DifferentiableAt ℝ refChart (transition base)) :
    first other base = reframe (first refChart (transition base)) (changeMatrix transition base) := by
  funext index
  change fderiv ℝ other base (axis index) = _
  rw [agree.fderiv_eq, fderiv_comp _ hr hc, ContinuousLinearMap.comp_apply,
    Cartan.NormalTube.clm_apply_eq_sum (fderiv ℝ refChart (transition base))]
  rfl

theorem increment_of_transition {other refChart : Space 5 → Space 7} {base : Space 5}
    {transition : Space 5 → Space 5} (agree : other =ᶠ[𝓝 base] refChart ∘ transition)
    (hc : DifferentiableAt ℝ transition base) (hr : DifferentiableAt ℝ refChart (transition base))
    (injective : Function.Injective (fderiv ℝ other base)) {deform : Space 7 → Space 7}
    (hm : DifferentiableAt ℝ (deform ∘ refChart) (transition base)) (scale : ℝ) :
    increment scale deform other base = increment scale deform refChart (transition base) := by
  have frames := first_of_transition agree hc hr
  have nonzero : (changeMatrix transition base).det ≠ 0 := by
    have positive := metric_det_pos injective
    change 0 < (gram ℝ (first other base)).det at positive
    rw [frames, gram_det_reframe] at positive
    intro hz; simp [hz] at positive
  have movedAgree : deform ∘ other =ᶠ[𝓝 base] (deform ∘ refChart) ∘ transition :=
    agree.mono fun _ eq => congrArg deform eq
  have movedFrames := first_of_transition movedAgree hc hm
  rw [increment, weightedElement_reframe movedFrames movedAgree.self_of_nhds nonzero,
    weightedElement_reframe frames agree.self_of_nhds nonzero, areaElement_reframe frames, ← mul_sub,
    mul_div_mul_left _ _ (abs_ne_zero.mpr nonzero)]
  rfl

end Cartan.AngularChartIncrement
