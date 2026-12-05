import Cartan.Lib.AngularCylinderContactGeometry

noncomputable section

open scoped ContDiff

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point direction : Point size} {field : Point size → ℝ}

abbrev cylPairMap : Point size →L[ℝ] Point size →L[ℝ] ℝ := pairingForm.toContinuousBilinearMap

def tangentMap (point : Point size) : Point size →L[ℝ] Point size :=
  ContinuousLinearMap.id ℝ _ - ContinuousLinearMap.smulRightL ℝ _ _
    (cylPairMap ((0, point.2) : Point size)) (0, point.2)

theorem tangentMap_apply (pos vec : Point size) : tangentMap pos vec = tangent pos vec := by
  change vec - pairing ((0, pos.2) : Point size) vec • ((0, pos.2) : Point size) = _
  ext <;> simp [pairing, tangent]

theorem tangentMap_diff : DifferentiableAt ℝ (tangentMap (size := size)) point := by
  unfold tangentMap
  fun_prop

def hessianMap (field : Point size → ℝ) (point : Point size) : Point size →L[ℝ] Point size →L[ℝ] ℝ :=
  ((cylPairMap.precompR (Point size)).flip (tangentMap point)).comp
    ((fderiv ℝ (grad field) point).comp (tangentMap point))

theorem hessianMap_apply (field : Point size → ℝ) (pos left right : Point size) :
    hessianMap field pos left right = hessian field pos left right := by
  change pairing (fderiv ℝ (grad field) pos (tangentMap pos left)) (tangentMap pos right) = _
  rw [tangentMap_apply, tangentMap_apply]; rfl

theorem hessianMap_diff (hf : ContDiffAt ℝ ∞ field point) :
    DifferentiableAt ℝ (hessianMap field) point := by
  have hd := ((gradSmoothAt hf).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (((cylPairMap.precompR (Point size)).flip).differentiableAt.comp point tangentMap_diff).clm_comp
    (hd.clm_comp tangentMap_diff)

theorem eval_deriv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {form : E → F →L[ℝ] G} {vec : E → F} {pos : E} (hform : DifferentiableAt ℝ form pos)
    (hvec : DifferentiableAt ℝ vec pos) (dir : E) :
    fderiv ℝ (fun y => form y (vec y)) pos dir = form pos (fderiv ℝ vec pos dir) +
      fderiv ℝ form pos dir (vec pos) := by rw [fderiv_clm_apply hform hvec]; rfl

theorem moving_form_deriv {form : Point size → Point size →L[ℝ] Point size →L[ℝ] ℝ}
    {left right : Point size → Point size} (hb : DifferentiableAt ℝ form point)
    (hl : DifferentiableAt ℝ left point) (hr : DifferentiableAt ℝ right point) (dir : Point size) :
    fderiv ℝ (fun y => form y (left y) (right y)) point dir =
      form point (left point) (fderiv ℝ right point dir) + form point (fderiv ℝ left point dir) (right point) +
      fderiv ℝ form point dir (left point) (right point) := by
  rw [eval_deriv (hb.clm_apply hl) hr, eval_deriv hb hl]
  simp only [ContinuousLinearMap.add_apply]; ring

theorem third_eq_form (hf : ContDiffAt ℝ ∞ field point) (hd : IsTangent point direction)
    (left right : Point size) : third field point direction left right =
      fderiv ℝ (hessianMap field) point direction left right := by
  simp only [third, tangent_fixed hd, ← hessianMap_apply]
  rw [moving_form_deriv (hessianMap_diff hf) (differentiableAt_const left) (differentiableAt_const right)]
  simp

theorem hessian_tangent_left (hx : inner ℝ point.2 point.2 = 1) (left right : Point size) :
    hessian field point (tangent point left) right = hessian field point left right := by
  simp only [hessian, tangent_fixed (tangent_mem hx left)]

theorem hessian_tangent_right (hx : inner ℝ point.2 point.2 = 1) (left right : Point size) :
    hessian field point left (tangent point right) = hessian field point left right := by
  simp only [hessian, tangent_fixed (tangent_mem hx right)]

theorem contraction_diff {normal : Point size → Point size} (hf : ContDiffAt ℝ ∞ field point)
    (hn : DifferentiableAt ℝ normal point) :
    DifferentiableAt ℝ (fun y => hessian field y (normal y) (normal y)) point := by
  simp only [← hessianMap_apply]
  exact ((hessianMap_diff hf).clm_apply hn).clm_apply hn

theorem normal_contraction_deriv {level : Point size → ℝ} (hf : ContDiffAt ℝ ∞ field point)
    (hx : inner ℝ point.2 point.2 = 1) (hd : IsTangent point direction)
    (hn : DifferentiableAt ℝ (unitNormal level) point) :
    fderiv ℝ (fun y => hessian field y (unitNormal level y) (unitNormal level y)) point direction =
      hessian field point (unitNormal level point) (normalVariation level point direction) +
      hessian field point (normalVariation level point direction) (unitNormal level point) +
      third field point direction (unitNormal level point) (unitNormal level point) := by
  simp only [normalVariation, hessian_tangent_left hx, hessian_tangent_right hx, third_eq_form hf hd,
    ← hessianMap_apply]
  exact moving_form_deriv (hessianMap_diff hf) hn hn direction

end Cartan.AngularCylinder.Contact
