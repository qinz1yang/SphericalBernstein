import Cartan.Lib.FoldedTestClosureGeometry
import Cartan.Lib.FoldedTestClosureMasks

noncomputable section

open Set Real
open scoped ContDiff

namespace Cartan.FoldedTestClosureProduct

open Folded SharpContinuation FoldedBracketingDensity FoldedBracketingCoefficients
open FoldedTestClosureGeometry FoldedTestClosureMasks

def error (rad ang : ℝ → ℝ) (speed : Field ℝ) := speed - trunc rad ang speed

def faceCost (param : ℝ) (sectionMap : Field (Vec 4)) (speed : Field ℝ) (time label : ℝ) :=
  weight param sectionMap time label * speed time label ^ 2 * angleCoeff param sectionMap time label

private theorem three_sq (first second third : ℝ) :
    (first + second + third)^2 ≤ 3 * (first^2 + second^2 + third^2) := by
  nlinarith only [sq_nonneg (first-second),sq_nonneg (second-third),sq_nonneg (third-first)]

private theorem mask_sq (value : ℝ) {mask : ℝ} (mem : mask ∈ Icc 0 1) :
    (mask * value)^2 ≤ value^2 := by simpa only [mul_comm mask] using ChamberTrialClipEnergy.clamp_sq value mask mem

private theorem product_ineq (value radialD angleD rate drift length den mass rad angle dRad dAngle : ℝ)
    (massPos : 0 ≤ mass) (denOne : 1 ≤ den) (hr : rad ∈ Icc 0 1) (ha : angle ∈ Icc 0 1) :
    let remain := 1-rad*angle
    let newX := remain * radialD - dRad * angle * value
    let newZ := remain * angleD - rad * dAngle * value
    mass * ((remain * value)^2 + ((rate*newX-drift*newZ)^2/den + newZ^2/length^2)) ≤
      3 * (mass * (value^2 + ((rate*radialD-drift*angleD)^2/den + angleD^2/length^2))) +
      3 * (mass * value^2) * rate^2 * dRad^2 +
      3 * rad^2 * (mass * value^2 * (drift^2+(length^2)⁻¹)) * dAngle^2 := by
  dsimp only
  let remain := 1-rad*angle
  let oldT := rate*radialD-drift*angleD
  let timeTerm := rate*dRad*value
  let angTerm := rad*dAngle*value
  have keep : remain ∈ Icc 0 1 := ⟨sub_nonneg.mpr (mul_le_one₀ hr.2 ha.1 ha.2),
    sub_le_self _ (mul_nonneg hr.1 ha.1)⟩
  have timeBound : (remain*oldT + angle*(-timeTerm) + drift*angTerm)^2 ≤
      3 * (oldT^2+timeTerm^2+(drift*angTerm)^2) := by
    have first := mask_sq oldT keep
    have second := mask_sq (-timeTerm) ha
    rw [neg_sq] at second
    linarith only [three_sq (remain*oldT) (angle*(-timeTerm)) (drift*angTerm), first, second]
  have tnorm : (remain*oldT + angle*(-timeTerm) + drift*angTerm)^2/den ≤
      3 * (oldT^2/den+timeTerm^2+(drift*angTerm)^2) := calc
    _ ≤ (3 * (oldT^2+timeTerm^2+(drift*angTerm)^2))/den := div_le_div_of_nonneg_right timeBound (by linarith)
    _ = 3 * (oldT^2/den+timeTerm^2/den+(drift*angTerm)^2/den) := by ring
    _ ≤ _ := by linarith only [div_le_self (sq_nonneg timeTerm) denOne, div_le_self (sq_nonneg (drift*angTerm)) denOne]
  have zBound : (remain*angleD-angTerm)^2 ≤ 3 * (angleD^2+angTerm^2) := by
    have extra := three_sq (remain*angleD) (-angTerm) 0
    simp only [add_zero,zero_pow (by decide : 2 ≠ 0),neg_sq] at extra
    linarith only [mask_sq angleD keep, extra]
  have znorm := div_le_div_of_nonneg_right zBound (sq_nonneg length)
  have mixed : rate * (remain*radialD - dRad*angle*value) - drift*(remain*angleD-angTerm) =
      remain*oldT + angle*(-timeTerm) + drift*angTerm := by dsimp [oldT,timeTerm]; ring
  change mass * ((remain*value)^2 + ((rate * (remain*radialD - dRad*angle*value) - drift*(remain*angleD-angTerm))^2/den +
    (remain*angleD-angTerm)^2/length^2)) ≤ _
  rw [mixed]
  have vBound : (remain*value)^2 ≤ 3*value^2 := by linarith only [mask_sq value keep,sq_nonneg value]
  have combined := mul_le_mul_of_nonneg_left (add_le_add vBound (add_le_add tnorm znorm)) massPos
  refine combined.trans_eq ?_
  dsimp [oldT,timeTerm,angTerm]; ring

theorem density_bound {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}
    (geometry : Bounds param sectionMap) (smooth : ChamberSmooth speed)
    {rad ang : ℝ → ℝ} (time : ℝ) {label : ℝ} (hl : label ∈ chamber)
    (dr : DifferentiableAt ℝ rad time) (da : DifferentiableAt ℝ ang label)
    (hr : rad time ∈ Icc 0 1) (ha : ang label ∈ Icc 0 1) :
    density param sectionMap (error rad ang speed) time label ≤
      3 * density param sectionMap speed time label +
      3 * (weight param sectionMap time label * speed time label ^ 2) * timeRate param time ^ 2 * (deriv rad time)^2 +
      3 * (rad time)^2 * faceCost param sectionMap speed time label * (deriv ang label)^2 := by
  let remain := 1-rad time*ang label
  let sl := measureSlice (sectionSlice sectionMap) param time label
  have sm := FoldedBracketingAngular.height_at smooth time hl
  have dx := (sm.comp time (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide) |>.hasDerivAt
  have dz := FoldedBracketingAngular.height_deriv smooth time hl
  have xEq : derivAxis 0 (error rad ang speed) time label = remain * derivAxis 0 speed time label -
      deriv rad time * ang label * speed time label := by
    have h := (dx.sub ((dr.hasDerivAt.mul_const (ang label)).mul dx)).deriv
    change derivAxis 0 (error rad ang speed) time label = _ at h
    rw [h]; dsimp [remain,derivAxis,Function.comp_def,Function.uncurry]; ring
  have zEq : derivAxis 1 (error rad ang speed) time label = remain * derivAxis 1 speed time label -
      rad time * deriv ang label * speed time label := by
    have h := (dz.sub ((da.hasDerivAt.const_mul (rad time)).mul dz)).deriv
    change derivAxis 1 (error rad ang speed) time label = _ at h
    rw [h]; dsimp [remain]; ring
  have valEq : error rad ang speed time label = remain * speed time label := by
    change speed time label - rad time * ang label * speed time label = _
    dsimp [remain]; ring
  have alg := product_ineq (speed time label) (derivAxis 0 speed time label) (derivAxis 1 speed time label)
    (timeRate param time) sl.drift sl.length (1+sl.speed^2) (weight param sectionMap time label)
    (rad time) (ang label) (deriv rad time) (deriv ang label) (weight_bounds geometry time hl).1
    (le_add_of_nonneg_right (sq_nonneg _)) hr ha
  simpa only [density,slopeSq,valEq,xEq,zEq] using! alg

theorem face_bounds {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}
    (geometry : Bounds param sectionMap) (regular : WallRegular param sectionMap) (jet : ClosedJet param sectionMap speed)
    (smooth : ChamberSmooth speed) (cont : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → speed time (-label) = -speed time label)
    (index : ℕ) : ∃ face : ℝ, 0 ≤ face ∧ ∀ time ∈ band index, ∀ label ∈ chamber,
      faceCost param sectionMap speed time label ≤ face * label ∧
      faceCost param sectionMap speed time label ≤ face * (FoldedTestClosureMasks.edge-label) := by
  obtain ⟨bound,hb,coeff⟩ := compact_angle_bound regular (band index) isCompact_Icc
  refine ⟨14000*bound,by positivity,?_⟩
  intro time ht label hl
  have pos := (weight_bounds geometry time hl).1
  have upper := (weight_bounds geometry time hl).2
  have cap := jet.1 time label ⟨by linarith [hl.1, pi_pos],hl.2.le⟩
  have value : |speed time label| ≤ 1 := cap.trans (by norm_num)
  have valSq : speed time label ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) value 2
  have seam := seam_value geometry jet smooth cont odd time hl
  have seamSq : speed time label ^ 2 ≤ 2*label := by
    calc
      _ = |speed time label| * |speed time label| := by rw [← sq, sq_abs]
      _ ≤ 1 * (2*label) := mul_le_mul value seam (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have co := coeff time ht label (Ioo_subset_Icc_self hl)
  have cn : 0 ≤ angleCoeff param sectionMap time label := by unfold angleCoeff; positivity
  constructor
  · calc
      _ ≤ (1500 * (2*label))*bound := mul_le_mul (mul_le_mul upper seamSq (sq_nonneg _) (by norm_num)) co cn
        (by have := hl.1; positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hl.1.le hb]
  · calc
      _ ≤ (14000*(FoldedTestClosureMasks.edge-label) * 1)*bound := mul_le_mul
        (mul_le_mul (focal_weight geometry regular time hl) valSq (sq_nonneg _) (by have := sub_nonneg.mpr hl.2.le; positivity))
        co cn (by have := sub_nonneg.mpr hl.2.le; positivity)
      _ = _ := by ring

end Cartan.FoldedTestClosureProduct
