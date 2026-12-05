import Mathlib
import Cartan.Defs

noncomputable section

open Matrix

namespace Cartan.CellSchurSquareCompletion

theorem form_double (form : Form) (velocity : Coords 2) (value : ℝ) :
    form.eval (velocity + velocity) (value + value) = 4 * form.eval velocity value := by
  simp only [Form.eval, quadratic, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem diagonal_energy (field : Field Form) (weight height : Field ℝ) :
    cellBilinear field weight height height = squareIntegral (fun time angle =>
      weight time angle * (field time angle).eval (fun axis => derivAxis axis height time angle)
        (height time angle)) := by
  unfold cellBilinear
  congr 1
  funext time angle
  dsimp only
  rw [form_double]
  ring

theorem inverse_pairing {size : ℕ} {matrix : SqMat size} (positive : matrix.PosDef)
    (first second : Coords size) :
    2 * (first ⬝ᵥ second) ≤ quadratic matrix first + quadratic matrix⁻¹ second := by
  let dual := matrix⁻¹ *ᵥ second
  have cancel : matrix *ᵥ dual = second := by
    rw [show dual = _ from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'), Matrix.one_mulVec]
  have symmetry := positive.isHermitian.isSymm.dotProduct_mulVec_comm (x := dual) (y := first)
  rw [cancel] at symmetry
  have nonneg := positive.posSemidef.dotProduct_mulVec_nonneg (first - dual)
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, cancel] at nonneg
  change 2 * (first ⬝ᵥ second) ≤ first ⬝ᵥ matrix *ᵥ first + second ⬝ᵥ dual
  rw [dotProduct_comm second dual]
  linarith

theorem pivot_bound {size : ℕ} {principal : SqMat size} (symm : principal.IsSymm)
    (offset faces : Coords size) (cost mean weight : ℝ) (weight_nonneg : 0 ≤ weight)
    (pivot_pos : 0 < quadratic principal offset - cost) :
    quadratic (Matrix.of fun first second => weight * (principal first second -
      (principal *ᵥ offset) first * (principal *ᵥ offset) second /
        (quadratic principal offset - cost))) faces ≤
      weight * (quadratic principal (faces - mean • offset) - cost * mean ^ 2) := by
  let pivot := quadratic principal offset - cost
  let coupled := principal *ᵥ offset
  have matrix_eq : (Matrix.of fun first second => weight * (principal first second -
      coupled first * coupled second / pivot)) =
      weight • (principal - pivot⁻¹ • Matrix.vecMulVec coupled coupled) := by
    ext first second
    simp [Matrix.vecMulVec, div_eq_mul_inv, mul_comm]
  change quadratic _ faces ≤ _
  rw [matrix_eq]
  have comm := symm.dotProduct_mulVec_comm (x := offset) (y := faces)
  simp only [quadratic, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  rw [comm, dotProduct_comm coupled faces]
  change _ ≤ faces ⬝ᵥ principal *ᵥ faces - mean * (faces ⬝ᵥ coupled) -
    mean * ((faces ⬝ᵥ coupled) - mean * quadratic principal offset) - cost * mean ^ 2
  have h := div_nonneg (sq_nonneg (pivot * mean - faces ⬝ᵥ coupled)) pivot_pos.le
  have hp : pivot ≠ 0 := pivot_pos.ne'
  apply le_of_sub_nonneg
  convert h using 1 <;> field_simp [hp] <;> dsimp [pivot] <;> ring

end Cartan.CellSchurSquareCompletion
