import Cartan.Lib.MeridianSweepDifferential

noncomputable section

open Function Set Matrix
open scoped InnerProductSpace

namespace Cartan.MeridianAngularGram

open FoldedBindingMatrix MeridianFlagDifferential

def weights (count : ℕ) (point : Vec 4) : Fin (count+3) → ℝ :=
  Fin.append (fun _ : Fin count => point 2) (gap point.ofLp)

def coeff {count : ℕ} (axial : Vec count) (mat : Vec 5) : Fin (count+3) → ℝ :=
  Fin.append (fun idx => axial idx) ![mat 2, mat 3, mat 4]

def shifted (point : Vec 4) (mat : Vec 5) : Vec 5 := point 0 • mat + point 1 • rate mat

theorem shifted_eq (point mat) (zero : mat 0 = 0) (one : mat 1 = 0) :
    shifted point mat = !₂[0, 0, gap point.ofLp 0 * mat 2, gap point.ofLp 1 * mat 3, gap point.ofLp 2 * mat 4] := by
  ext idx
  fin_cases idx <;> simp [shifted, rate, gap, zero, one] <;> ring

theorem split_pair {count : ℕ} (ax ay : Vec count) (mat other : Vec 5) (zero : mat 0 = 0) (one : mat 1 = 0) :
    ⟪ax, ay⟫_ℝ + ⟪mat, other⟫_ℝ = ∑ idx, coeff ax mat idx * coeff ay other idx := by
  rw [Fin.sum_univ_add]
  simp only [coeff, Fin.append_left, Fin.append_right, Fin.sum_univ_three]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five, zero, one, mul_comm]

theorem weighted_pair {count : ℕ} (point : Vec 4) (ax ay : Vec count) (mat other : Vec 5)
    (zero : mat 0 = 0) (one : mat 1 = 0) (zero' : other 0 = 0) (one' : other 1 = 0) :
    point 2 * (point 2 * ⟪ax, ay⟫_ℝ) + ⟪shifted point mat, shifted point other⟫_ℝ =
      ∑ idx, (weights count point idx * coeff ax mat idx) * (weights count point idx * coeff ay other idx) := by
  rw [Fin.sum_univ_add]
  simp only [weights, coeff, Fin.append_left, Fin.append_right, Fin.sum_univ_three]
  rw [shifted_eq point mat zero one, shifted_eq point other zero' one']
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem diagonal_shifted_inner (point delta : Vec 4) (mat : Vec 5) (zero : mat 0 = 0) (one : mat 1 = 0) :
    ⟪shifted point mat, FoldedBindingMatrix.diagonal (delta 0) (delta 1)⟫_ℝ = 0 := by
  rw [shifted_eq point mat zero one]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five, FoldedBindingMatrix.diagonal]

theorem weighted_gram_det {dim : ℕ} {source target matrix : SqMat dim} (scales : Fin dim → ℝ)
    (baseline : ∀ row col, source row col = ∑ idx, matrix idx row * matrix idx col)
    (adjusted : ∀ row col, target row col = ∑ idx, (scales idx * matrix idx row) * (scales idx * matrix idx col)) :
    target.det = (∏ idx, scales idx) ^ 2 * source.det := by
  have src : source = matrixᵀ * matrix := Matrix.ext baseline
  let scaled := Matrix.diagonal scales * matrix
  have tgt : target = scaledᵀ * scaled := by
    ext row col
    rw [adjusted, Matrix.mul_apply]; simp [scaled, Matrix.diagonal_mul]
  simp only [tgt, src, scaled, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]; ring

theorem block_det {dim : ℕ} {joint : SqMat (dim+2)} (angle : SqMat dim) (site : SqMat 2)
    (left : ∀ row col : Fin dim, joint (row.castAdd 2) (col.castAdd 2) = angle row col)
    (right : ∀ row col : Fin 2, joint (row.natAdd dim) (col.natAdd dim) = site row col)
    (cross : ∀ (row : Fin dim) (col : Fin 2), joint (col.natAdd dim) (row.castAdd 2) = 0) :
    joint.det = angle.det * site.det := by
  let top := Matrix.of fun (row : Fin dim) (col : Fin 2) => joint (row.castAdd 2) (col.natAdd dim)
  have blocks : joint.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks angle top 0 site := by
    ext row col
    rcases row with row | row <;> rcases col with col | col
    · exact left row col
    · rfl
    · exact cross col row
    · exact right row col
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv joint, blocks, Matrix.det_fromBlocks_zero₂₁]

end Cartan.MeridianAngularGram
