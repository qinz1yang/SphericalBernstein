import Cartan.Defs

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Cartan.SchauderSlopeAreaHessian

theorem positive_slope_hessian {dim : ℕ} (weight speed : ℝ) (offset : Vec dim)
    (metric : SqMat dim) (weight_pos : 0 < weight) (speed_pos : 0 < speed)
    (positive : metric.PosDef) (base correction : Vec dim) :
    let density := fun slope : Vec dim => weight * Real.sqrt (1 +
      ⟪offset + speed • slope, Matrix.toEuclideanCLM (𝕜 := ℝ) metric (offset + speed • slope)⟫_ℝ)
    let coeff := fderiv ℝ (fun slope => gradient density slope - correction) base
    (∀ left right, ⟪coeff left, right⟫_ℝ = ⟪left, coeff right⟫_ℝ) ∧
      ∀ vec ≠ 0, 0 < ⟪coeff vec, vec⟫_ℝ := by
  classical
  let operator := Matrix.toEuclideanCLM (𝕜 := ℝ) metric
  let raised (slope : Vec dim) := offset + speed • slope
  let pushed (slope : Vec dim) := operator (raised slope)
  let energy (slope : Vec dim) := 1 + ⟪raised slope, pushed slope⟫_ℝ
  let root (slope : Vec dim) := Real.sqrt (energy slope)
  let density (slope : Vec dim) := weight * root slope
  let coeff := fderiv ℝ (fun slope => gradient density slope - correction) base
  change (∀ left right, ⟪coeff left, right⟫_ℝ = ⟪left, coeff right⟫_ℝ) ∧ _
  have symmetric (left right : Vec dim) : ⟪operator left, right⟫_ℝ = ⟪left, operator right⟫_ℝ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr positive.isHermitian) left right
  have energy_pos (slope : Vec dim) : 0 < energy slope := by
    have nonneg : 0 ≤ ⟪raised slope, pushed slope⟫_ℝ := by
      simpa [pushed, operator, Matrix.inner_toEuclideanCLM] using
        positive.posSemidef.dotProduct_mulVec_nonneg (raised slope : Fin dim → ℝ)
    exact add_pos_of_pos_of_nonneg zero_lt_one nonneg
  have root_pos (slope : Vec dim) : 0 < root slope := Real.sqrt_pos.mpr (energy_pos slope)
  have raised_deriv (slope : Vec dim) : HasFDerivAt raised (speed • ContinuousLinearMap.id ℝ _) slope :=
    ((hasFDerivAt_id slope).const_smul speed).const_add offset
  have pushed_deriv (slope : Vec dim) : HasFDerivAt pushed (speed • operator) slope := by
    apply (operator.hasFDerivAt.comp slope (raised_deriv slope)).congr_fderiv
    ext direction : 1
    simp
  have energy_deriv (slope : Vec dim) : HasFDerivAt energy
      ((2 * speed) • innerSL ℝ (pushed slope)) slope := by
    apply (((raised_deriv slope).inner ℝ (pushed_deriv slope)).const_add 1).congr_fderiv
    ext direction : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
      innerSL_apply_apply, smul_eq_mul]
    rw [← symmetric (raised slope) direction, real_inner_comm direction (pushed slope)]
    ring
  have root_deriv (slope : Vec dim) : HasFDerivAt root
      ((speed / root slope) • innerSL ℝ (pushed slope)) slope := by
    apply ((energy_deriv slope).sqrt (energy_pos slope).ne').congr_fderiv
    rw [smul_smul]
    congr 1
    change 1 / (2 * root slope) * (2 * speed) = speed / root slope
    field_simp [(root_pos slope).ne']
  have grad_eq (slope : Vec dim) : gradient density slope =
      ((weight * speed) * (root slope)⁻¹) • pushed slope := by
    apply ext_inner_right ℝ
    intro direction
    rw [inner_gradient_left]
    change fderiv ℝ (fun arg => weight * root arg) slope direction = _
    rw [((root_deriv slope).const_mul weight).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, div_eq_mul_inv]
    ring
  have inverse_deriv := (hasDerivAt_inv (root_pos base).ne').comp_hasFDerivAt base (root_deriv base)
  have flux_deriv := (((inverse_deriv.const_mul (weight * speed)).smul (pushed_deriv base)).sub
    (hasFDerivAt_const (𝕜 := ℝ) correction base))
  have flux_eq : fderiv ℝ (fun slope => ((weight * speed) * (root slope)⁻¹) • pushed slope - correction)
      base = _ := flux_deriv.fderiv
  have pairing (left right : Vec dim) : ⟪coeff left, right⟫_ℝ =
      (weight * speed ^ 2 / root base ^ 3) *
        (root base ^ 2 * ⟪operator left, right⟫_ℝ -
          ⟪pushed base, left⟫_ℝ * ⟪pushed base, right⟫_ℝ) := by
    dsimp only [coeff]
    simp_rw [grad_eq]
    rw [flux_eq]
    simp only [sub_zero, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Function.comp_apply, inner_add_left, real_inner_smul_left, innerSL_apply_apply, smul_eq_mul]
    field_simp [(root_pos base).ne'] <;> ring
  constructor
  · intro left right
    rw [← real_inner_comm left (coeff right), pairing, pairing, symmetric left right,
      ← real_inner_comm left (operator right)]
    ring
  · intro vec nonzero
    change 0 < ⟪coeff vec, vec⟫_ℝ
    rw [pairing]
    apply mul_pos (div_pos (mul_pos weight_pos (sq_pos_of_pos speed_pos)) (pow_pos (root_pos base) 3))
    have coords_ne : (vec : Fin dim → ℝ) ≠ 0 := fun equal => nonzero (by ext index; exact congrFun equal index)
    have strict : 0 < ⟪vec, operator vec⟫_ℝ := by
      simpa [operator, Matrix.inner_toEuclideanCLM] using positive.dotProduct_mulVec_pos coords_ne
    have cauchy : ⟪vec, pushed base⟫_ℝ * ⟪vec, pushed base⟫_ℝ ≤
        ⟪vec, operator vec⟫_ℝ * ⟪raised base, pushed base⟫_ℝ := by
      simpa [pushed, operator, Matrix.inner_toEuclideanCLM] using
        positive.star_dotProduct_mulVec_mul_le (vec : Fin dim → ℝ) (raised base : Fin dim → ℝ)
    rw [show root base ^ 2 = energy base from Real.sq_sqrt (energy_pos base).le,
      ← real_inner_comm (operator vec) vec, ← real_inner_comm (pushed base) vec]
    dsimp only [energy]
    nlinarith

end Cartan.SchauderSlopeAreaHessian
