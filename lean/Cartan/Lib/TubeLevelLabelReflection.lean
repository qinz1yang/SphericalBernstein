import Cartan.Lib.FoldedLevelRayMotions
import Cartan.Lib.FoldedChamberHessianFiber

noncomputable section

namespace Cartan.TubeLevelLabelReflection

open FoldedOrbitGapReflection FoldedChamberHessianFiber
open scoped InnerProductSpace

private theorem deriv_mirror (curve : ℝ → Vec 3) (atLabel : ℝ) :
    deriv (fun label => mirror (curve label)) atLabel = mirror (deriv curve atLabel) := by
  let equiv := (FoldedLevelRayMotions.mirror.toLinearIsometryEquiv rfl).toContinuousLinearEquiv
  exact congrArg (fun lin : ℝ →L[ℝ] Vec 3 => lin 1) (equiv.comp_fderiv (f := curve) (x := atLabel))

private theorem inner_mirror (first second : Vec 3) : ⟪mirror first, mirror second⟫_ℝ = ⟪first,second⟫_ℝ :=
  FoldedLevelRayMotions.mirror.inner_map_map first second

abbrev indexAt (index : Fin 4) : Fin 4 := Fin.cases (0 : Fin 4) (fun slot => (swapGap slot).succ) index

theorem reflected_fiber {points : Field (Vec 3)} (parity : ∀ time label, points time (-label) = mirror (points time label))
    (param time label : ℝ) :
    let right := dataAt points param time label
    let left := dataAt points param time (-label)
    left.speed = -right.speed ∧ left.gradient = right.gradient ∧ ∀ index, left.curv index = -right.curv (indexAt index) := by
  have tangent (clock angle : ℝ) : derivAxis 1 points clock (-angle) = -mirror (derivAxis 1 points clock angle) := by
    have same : (fun value => points clock (-value)) = fun value => mirror (points clock value) := funext (parity clock)
    have eqn := congrArg (fun curve : ℝ → Vec 3 => deriv curve angle) same
    rw [deriv_comp_neg, deriv_mirror] at eqn
    exact neg_eq_iff_eq_neg.mp eqn
  have acceleration : derivAxis 1 (derivAxis 1 points) time (-label) = mirror (derivAxis 1 (derivAxis 1 points) time label) := by
    have same := funext (tangent time)
    have eqn := congrArg (fun curve : ℝ → Vec 3 => deriv curve label) same
    change deriv (fun value => derivAxis 1 points time (-value)) label =
      deriv (fun value => -mirror (derivAxis 1 points time value)) label at eqn
    rw [deriv_comp_neg, deriv.fun_neg, deriv_mirror, neg_inj] at eqn
    exact eqn
  have normal (angle : ℝ) : sliceNormal points time (-angle) = -mirror (sliceNormal points time angle) := by
    rw [sliceNormal, parity, tangent, cross_mirror, sliceNormal]
    simp [direction, mirror_norm]
  have radial (angle : ℝ) : derivAxis 0 points time (-angle) = mirror (derivAxis 0 points time angle) := by
    change deriv (fun clock => points clock (-angle)) time = _
    rw [show (fun clock => points clock (-angle)) = _ from funext (parity · angle),deriv_mirror]
    rfl
  have speed (angle : ℝ) : (measureSlice points param time (-angle)).speed = -(measureSlice points param time angle).speed := by
    simp only [measureSlice, normal, radial, ← map_smul, inner_neg_right, inner_mirror]
  have speedD := congrArg (fun curve : ℝ → ℝ => deriv curve label) (funext speed)
  change deriv (fun value => (measureSlice points param time (-value)).speed) label =
    deriv (fun value => -(measureSlice points param time value).speed) label at speedD
  rw [deriv_comp_neg (fun value => (measureSlice points param time value).speed),deriv.fun_neg,neg_inj] at speedD
  have len : (measureSlice points param time (-label)).length = (measureSlice points param time label).length := by
    simp only [measureSlice, tangent, norm_neg, mirror_norm]
  refine ⟨speed label, congrArg₂ (· / ·) speedD len, ?_⟩
  intro index
  refine Fin.cases ?_ (fun slot => ?_) index
  · change ⟪derivAxis 1 (derivAxis 1 points) time (-label),sliceNormal points time (-label)⟫_ℝ /
        (measureSlice points param time (-label)).length^2 = -(_ / _)
    rw [acceleration,normal,len,inner_neg_right,inner_mirror,neg_div]
    rfl
  · change -sliceGap (sliceNormal points time (-label)) slot / sliceGap (points time (-label)) slot =
      -(-sliceGap (sliceNormal points time label) (swapGap slot) / sliceGap (points time label) (swapGap slot))
    have negGap (vec : Vec 3) : sliceGap (-vec) slot = -sliceGap vec slot := by
      fin_cases slot <;> simp [sliceGap, gap] <;> ring
    rw [normal,parity,negGap,mirror_gap,mirror_gap,neg_div]

theorem level_eq {points : Field (Vec 3)} (parity : ∀ time label, points time (-label) = mirror (points time label))
    (param time label angle : ℝ) : tubeLevel points param ![time,-label,-angle,0,0,0] =
      tubeLevel points param ![time,label,angle,0,0,0] := by
  let left := dataAt points param time (-label)
  let right := dataAt points param time label
  obtain ⟨speed,gradient,curv⟩ := reflected_fiber parity param time label
  change (if -angle = 0 then 1 else Real.tan (-angle) / -angle) * ((∑ i : Fin 4,
    (1 + left.curv i ^ 2) / (1 - left.curv i * Real.tan (-angle))) + left.gradient ^ 2 /
      ((1+left.speed^2)*(1-left.curv 0 * Real.tan (-angle)))) =
    (if angle = 0 then 1 else Real.tan angle / angle) * ((∑ i : Fin 4,
      (1 + right.curv i ^ 2) / (1 - right.curv i * Real.tan angle)) + right.gradient ^ 2 /
      ((1+right.speed^2)*(1-right.curv 0 * Real.tan angle)))
  change left.speed = -right.speed at speed
  change left.gradient = right.gradient at gradient
  change ∀ i, left.curv i = -right.curv (indexAt i) at curv
  simp only [Real.tan_neg, neg_div_neg_eq, neg_eq_zero, speed, gradient, curv, neg_sq, neg_mul_neg,
    Fin.sum_univ_four]
  simp only [show indexAt 0 = 0 from rfl, show indexAt 1 = 1 from rfl,
    show indexAt 2 = 3 from rfl, show indexAt 3 = 2 from rfl]
  ring

end Cartan.TubeLevelLabelReflection
