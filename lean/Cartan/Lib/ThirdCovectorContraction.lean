import Cartan.Defs

noncomputable section

open Matrix
open scoped Kronecker

namespace Cartan.ThirdCovectorContraction

variable {size : ℕ}

private def productVector (first second last : Coords size) (indices : Fin size × Fin size × Fin size) : ℝ :=
  first indices.1 * second indices.2.1 * last indices.2.2

private theorem sum_product (first second last : Coords size) :
    (∑ axis, first axis) * (∑ row, second row) * (∑ col, last col) =
      ∑ axis, ∑ row, ∑ col, first axis * second row * last col := by
  rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, mul_assoc]

private theorem product_mulVec (matrix : SqMat size) (first second last : Coords size) :
    (matrix ⊗ₖ (matrix ⊗ₖ matrix)) *ᵥ productVector first second last =
      productVector (matrix *ᵥ first) (matrix *ᵥ second) (matrix *ᵥ last) := by
  ext ⟨axis, row, col⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    productVector, sum_product]
  apply Finset.sum_congr rfl; intro axis' _
  apply Finset.sum_congr rfl; intro row' _
  apply Finset.sum_congr rfl; intro col' _
  ring

private theorem product_dot (first second last otherFirst otherSecond otherLast : Coords size) :
    productVector first second last ⬝ᵥ productVector otherFirst otherSecond otherLast =
      (first ⬝ᵥ otherFirst) * (second ⬝ᵥ otherSecond) * (last ⬝ᵥ otherLast) := by
  simp only [dotProduct, Fintype.sum_prod_type, productVector, sum_product]
  apply Finset.sum_congr rfl; intro axis _
  apply Finset.sum_congr rfl; intro row _
  apply Finset.sum_congr rfl; intro col _
  ring

theorem evaluation_sq_le (matrix : SqMat size) (positive : matrix.PosDef)
    (tensor : Fin size → Fin size → Fin size → ℝ) (first second last : Coords size) :
    (∑ axis, ∑ row, ∑ col, first axis * second row * last col * tensor axis row col) ^ 2 ≤
      (∑ axis, ∑ row, ∑ col, ∑ axis', ∑ row', ∑ col', matrix⁻¹ axis axis' *
        matrix⁻¹ row row' * matrix⁻¹ col col' * tensor axis row col * tensor axis' row' col') *
      (quadratic matrix first * quadratic matrix second * quadratic matrix last) := by
  let packed := fun indices : Fin size × Fin size × Fin size => tensor indices.1 indices.2.1 indices.2.2
  let raised := matrix⁻¹ ⊗ₖ (matrix⁻¹ ⊗ₖ matrix⁻¹)
  let lowered := productVector (matrix *ᵥ first) (matrix *ᵥ second) (matrix *ᵥ last)
  have pos : raised.PosDef := positive.inv.kronecker (positive.inv.kronecker positive.inv)
  have unit : IsUnit matrix.det := isUnit_iff_ne_zero.mpr positive.det_pos.ne'
  have cancel : raised *ᵥ lowered = productVector first second last := by
    simp only [raised, lowered, product_mulVec, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec]
  have cs := pos.star_dotProduct_mulVec_mul_le packed lowered
  change (packed ⬝ᵥ raised *ᵥ lowered) * (packed ⬝ᵥ raised *ᵥ lowered) ≤
    (packed ⬝ᵥ raised *ᵥ packed) * (lowered ⬝ᵥ raised *ᵥ lowered) at cs
  rw [cancel, product_dot] at cs
  have hs (weights : Coords size) : (matrix *ᵥ weights) ⬝ᵥ weights = quadratic matrix weights :=
    dotProduct_comm _ _
  simp only [hs] at cs
  have eval : packed ⬝ᵥ productVector first second last =
      ∑ axis, ∑ row, ∑ col, first axis * second row * last col * tensor axis row col := by
    simp only [packed, productVector, dotProduct, Fintype.sum_prod_type, mul_comm]
  have normEq : packed ⬝ᵥ raised *ᵥ packed = ∑ axis, ∑ row, ∑ col, ∑ axis', ∑ row', ∑ col',
      matrix⁻¹ axis axis' * matrix⁻¹ row row' * matrix⁻¹ col col' * tensor axis row col * tensor axis' row' col' := by
    simp only [packed, raised, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  simpa only [eval, normEq, pow_two] using cs

end Cartan.ThirdCovectorContraction
