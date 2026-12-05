import Cartan.Lib.RoundMeanOrthonormalTrace
import Cartan.Lib.RoundPatchNormalLine
import Cartan.Proof.cartan_equator_normal_extension_slope_sq

noncomputable section

open Cartan.Round
open scoped InnerProductSpace Matrix

namespace Cartan.BindingTraceCofactorChange

def coordinates (change : Vec 2 →L[ℝ] Vec 2) : SqMat 2 :=
  fun row col => change (axis col) row

theorem coordinates_det (change : Vec 2 →L[ℝ] Vec 2) :
    (coordinates change).det = change.toLinearMap.det := by
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have mat : coordinates change = LinearMap.toMatrix basis basis change.toLinearMap := by
    ext row col
    simp [coordinates, LinearMap.toMatrix_apply, basis, axis]
  rw [mat, LinearMap.det_toMatrix]

def raw (point left right : Vec 4) : Vec 4 :=
  WithLp.toLp 2 (exteriorNormal ![point.ofLp, left.ofLp, right.ofLp])

theorem raw_change (point : Vec 4) (tangent : Vec 2 →L[ℝ] Vec 4) (change : Vec 2 →L[ℝ] Vec 2) :
    raw point (tangent (change (axis 0))) (tangent (change (axis 1))) =
      (coordinates change).det • raw point (tangent (axis 0)) (tangent (axis 1)) := by
  have expand (vec : Vec 2) := (derivative_frame_expansion tangent vec).symm
  simp only [Fin.sum_univ_two] at expand
  rw [expand (change (axis 0)), expand (change (axis 1))]
  ext slot
  simp [raw, coordinates, exteriorNormal, Matrix.det_fin_two, Matrix.det_fin_three,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem normal_change (point : Vec 4) (tangent : Vec 2 →L[ℝ] Vec 4) (change : Vec 2 →L[ℝ] Vec 2)
    (positive : 0 < change.toLinearMap.det) :
    direction (raw point (tangent (change (axis 0))) (tangent (change (axis 1)))) =
      direction (raw point (tangent (axis 0)) (tangent (axis 1))) := by
  rw [raw_change, coordinates_det, Proof.EquatorNormalExtensionSlopeSq.direction_smul_pos positive]

theorem raw_eq_neg (point left right : Vec 4) :
    raw point left right = -RoundPatchNormalLine.cofactor ![point, left, right] := by
  ext slot
  change (-1 : ℝ) ^ (slot.val + 3) * _ = -((-1 : ℝ) ^ slot.val * _)
  rw [pow_add]
  have rows : (![point.ofLp, left.ofLp, right.ofLp] : Fin 3 → Fin 4 → ℝ) =
      fun row => (![point, left, right] : Fin 3 → Vec 4) row |>.ofLp := by
    funext row
    fin_cases row <;> rfl
  simp only [rows, show (-1 : ℝ) ^ 3 = -1 by norm_num, mul_neg, mul_one, neg_mul]
  rfl

theorem tangent_perp (point : Vec 4) (tangent : Vec 2 →L[ℝ] Vec 4) (vec : Vec 2) :
    ⟪tangent vec, direction (raw point (tangent (axis 0)) (tangent (axis 1)))⟫_ℝ = 0 := by
  let rows : Fin 3 → Vec 4 := ![point, tangent (axis 0), tangent (axis 1)]
  have left := RoundPatchNormalLine.cofactor_perp rows 1
  have right := RoundPatchNormalLine.cofactor_perp rows 2
  rw [direction, real_inner_smul_right, raw_eq_neg, inner_neg_right,
    ← derivative_frame_expansion tangent vec, Fin.sum_univ_two, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  change _ * -(_ * ⟪rows 1, RoundPatchNormalLine.cofactor rows⟫_ℝ +
    _ * ⟪rows 2, RoundPatchNormalLine.cofactor rows⟫_ℝ) = 0
  simp [left, right]

theorem trace_congruence (metric form change : SqMat 2) (unitDet : IsUnit change.det) :
    ((changeᵀ * metric * change)⁻¹ * (changeᵀ * form * change)).trace =
      (metric⁻¹ * form).trace := by
  have transUnit : IsUnit changeᵀ.det := by simpa using unitDet
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ transUnit]
  rw [← Matrix.mul_assoc metric⁻¹ form change, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unitDet, Matrix.mul_one]

end Cartan.BindingTraceCofactorChange
