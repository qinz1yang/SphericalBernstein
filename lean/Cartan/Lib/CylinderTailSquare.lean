import Cartan.Defs

noncomputable section

open Matrix

namespace Cartan.CylinderTailSquare

theorem square_nonneg {size : ℕ} {mat : SqMat size} (positive : mat.PosDef)
    (linear velocity : Coords size) (value : ℝ) :
    0 ≤ quadratic mat velocity + 2 * value * (linear ⬝ᵥ velocity) +
      quadratic mat⁻¹ linear * value ^ 2 := by
  let offset := mat⁻¹ *ᵥ linear
  have cancel : mat *ᵥ offset = linear := by
    rw [show mat *ᵥ offset = (mat * mat⁻¹) *ᵥ linear from mulVec_mulVec ..,
      mat.mul_nonsing_inv ((isUnit_iff_isUnit_det mat).mp positive.isUnit), one_mulVec]
  have mixed := positive.isHermitian.isSymm.dotProduct_mulVec_comm (x := offset) (y := velocity)
  rw [cancel, dotProduct_comm velocity linear] at mixed
  have nonneg := positive.posSemidef.dotProduct_mulVec_nonneg (velocity + value • offset)
  simp only [star_trivial, mulVec_add, mulVec_smul, cancel, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, mixed] at nonneg
  unfold quadratic
  change 0 ≤ velocity ⬝ᵥ mat *ᵥ velocity + 2 * value * (linear ⬝ᵥ velocity) +
    (linear ⬝ᵥ offset) * value ^ 2
  rw [dotProduct_comm offset linear, dotProduct_comm velocity linear] at nonneg
  linarith only [nonneg]

theorem eval_pair (form : Form) (radial angular value : ℝ) :
    form.eval ![radial,angular] value =
      radial * (form.principal 0 0 * radial + form.principal 0 1 * angular) +
      angular * (form.principal 1 0 * radial + form.principal 1 1 * angular) +
      2 * value * (form.linear 0 * radial + form.linear 1 * angular) - form.potential * value ^ 2 := by
  simp [Form.eval, quadratic, dotProduct, mulVec, Fin.sum_univ_two]

private theorem reserved (form : Form) (first second cost : ℝ)
    (positive : (form.principal - diagonal ![first,second]).PosDef)
    (budget : form.potential + quadratic (form.principal - diagonal ![first,second])⁻¹ form.linear ≤ cost)
    (radial angular value : ℝ) : first * radial ^ 2 + second * angular ^ 2 - cost * value ^ 2 ≤
      form.eval ![radial,angular] value := by
  have square := square_nonneg positive form.linear ![radial,angular] value
  have major := mul_le_mul_of_nonneg_right budget (sq_nonneg value)
  rw [eval_pair]
  unfold quadratic at square major
  simp [dotProduct, Fin.sum_univ_two, mulVec, Matrix.sub_apply, Matrix.diagonal] at square
  simp [dotProduct, Fin.sum_univ_two, mulVec, Matrix.diagonal] at major
  nlinarith only [square, major]

theorem physical_reserve (form : Form) {rate : ℝ} (hrate : 1 ≤ rate) (first second cost : ℝ)
    (positive : ((amplified form rate).principal - diagonal ![first,second]).PosDef)
    (budget : (amplified form rate).potential +
      quadratic ((amplified form rate).principal - diagonal ![first,second])⁻¹
        (amplified form rate).linear ≤ cost) (radial angular value : ℝ) :
    first * radial ^ 2 + second * angular ^ 2 - cost * value ^ 2 ≤
      form.eval ![radial,angular] value := by
  have plus := reserved _ _ _ _ positive budget radial angular value
  have minus := reserved _ _ _ _ positive budget (-radial) angular value
  have wplus := mul_nonneg (sub_nonneg.mpr plus) (show 0 ≤ rate+1 by linarith)
  have wminus := mul_nonneg (sub_nonneg.mpr minus) (sub_nonneg.mpr hrate)
  apply le_of_mul_le_mul_right (a := 2 * rate) _ (by linarith : 0 < 2 * rate)
  simp [eval_pair, amplified, Matrix.of_apply] at wplus wminus ⊢
  linarith only [wplus, wminus]

end Cartan.CylinderTailSquare
