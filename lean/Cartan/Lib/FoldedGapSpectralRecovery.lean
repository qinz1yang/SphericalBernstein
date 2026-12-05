import Cartan.Lib.PolarDiagonalRecovery
import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

namespace Cartan.FoldedGapSpectralRecovery

open Polar FoldedSlice
open scoped Matrix

def diagonalPart (point : Vec 4) : traceFree := frame !₂[point 0, point 1, 0, 0, 0]

def planeGap (point : Vec 4) := sliceGap (nonaxial point)

def differences (values : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![values 0 - values 1, values 0 - values 2, values 2 - values 1]

theorem differences_eq (point : Vec 4) (index : Fin 3) :
    differences (eigenvalues point) index =
      (![2, 1, 1] index / √2) * planeGap point index := by
  have root : √(6 : ℝ) = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases index <;> simp [differences, eigenvalues, planeGap, sliceGap, gap, nonaxial, root] <;>
    field_simp <;> ring_nf <;> norm_num <;> ring

theorem difference_scale_pos (index : Fin 3) : (0 : ℝ) < ![2, 1, 1] index / √2 := by
  fin_cases index <;> norm_num

private def sorted (values : Fin 3 → ℝ) : Fin 3 → ℝ := ![values 0, values 2, values 1]

private theorem antitone_sorted {point : Vec 4} (ordered : ∀ index, 0 ≤ planeGap point index) :
    Antitone (sorted (eigenvalues point)) := by
  have nonneg (index : Fin 3) : 0 ≤ differences (eigenvalues point) index := by
    rw [differences_eq]
    exact mul_nonneg (difference_scale_pos index).le (ordered index)
  have first : eigenvalues point 2 ≤ eigenvalues point 0 := sub_nonneg.mp (nonneg 1)
  have second : eigenvalues point 1 ≤ eigenvalues point 2 := sub_nonneg.mp (nonneg 2)
  intro row col hle
  fin_cases row <;> fin_cases col <;> simp_all [sorted] <;> linarith

private theorem sorted_charpoly (values : Fin 3 → ℝ) :
    (Matrix.diagonal (sorted values)).charpoly = (Matrix.diagonal values).charpoly := by
  simp [Matrix.charpoly_diagonal, Fin.prod_univ_three, sorted, mul_right_comm]

theorem sample_eq_of_orbit {first second : Vec 4} (leftOrdered : ∀ index, 0 ≤ planeGap first index)
    (rightOrdered : ∀ index, 0 ≤ planeGap second index) (axial : first 2 = second 2)
    (height : first 3 = second 3) {left right : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (same : conjugate left (diagonalPart first) = conjugate right (diagonalPart second)) :
    first = second := by
  have poly := congrArg (fun matrix : traceFree => matrix.val.charpoly) same
  simp only [charpoly_polar_conjugate, diagonalPart, section_frame_diagonal] at poly
  have eq := ordered_values_unique (antitone_sorted leftOrdered) (antitone_sorted rightOrdered)
    ((sorted_charpoly _).trans (poly.trans (sorted_charpoly _).symm))
  have values : eigenvalues first = eigenvalues second := by
    funext index
    fin_cases index
    · exact congrFun eq 0
    · exact congrFun eq 2
    · exact congrFun eq 1
  rw [← coordOfValues_eigenvalues first, values, axial, height, coordOfValues_eigenvalues]

theorem block_refinement {source target : Vec 4}
    (gaps : ∀ index, planeGap target index = 0 → planeGap source index = 0) :
    ∀ row col, eigenvalues target row = eigenvalues target col →
      eigenvalues source row = eigenvalues source col := by
  have diff (index : Fin 3) (eq : differences (eigenvalues target) index = 0) :
      differences (eigenvalues source) index = 0 := by
    rw [differences_eq] at eq ⊢
    rw [gaps index ((mul_eq_zero.mp eq).resolve_left (difference_scale_pos index).ne'), mul_zero]
  have first (eq : eigenvalues target 0 = eigenvalues target 1) :
      eigenvalues source 0 = eigenvalues source 1 := sub_eq_zero.mp (diff 0 (sub_eq_zero.mpr eq))
  have second (eq : eigenvalues target 0 = eigenvalues target 2) :
      eigenvalues source 0 = eigenvalues source 2 := sub_eq_zero.mp (diff 1 (sub_eq_zero.mpr eq))
  have third (eq : eigenvalues target 2 = eigenvalues target 1) :
      eigenvalues source 2 = eigenvalues source 1 := sub_eq_zero.mp (diff 2 (sub_eq_zero.mpr eq))
  intro row col
  fin_cases row <;> fin_cases col <;> grind

private theorem equal_conjugates_iff (left right : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (first second : Mat) : left.val * first * left.valᵀ = right.val * second * right.valᵀ ↔
      first * (left.valᵀ * right.val) = (left.valᵀ * right.val) * second := by
  have rt (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : rot.val * rot.valᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp rot.property).1
  have tr (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : rot.valᵀ * rot.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp rot.property).1
  have rt_mul (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (matrix : Mat) :
      rot.val * (rot.valᵀ * matrix) = matrix := by rw [← Matrix.mul_assoc, rt, Matrix.one_mul]
  have tr_mul (rot : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (matrix : Mat) :
      rot.valᵀ * (rot.val * matrix) = matrix := by rw [← Matrix.mul_assoc, tr, Matrix.one_mul]
  constructor
  · intro eq
    simpa only [Matrix.mul_assoc, tr_mul, tr, Matrix.mul_one] using
      congrArg (fun matrix : Mat => left.valᵀ * matrix * right.val) eq
  · intro eq
    simpa only [Matrix.mul_assoc, rt_mul, rt, Matrix.mul_one] using
      congrArg (fun matrix : Mat => left.val * matrix * right.valᵀ) eq

theorem conjugate_source_eq {source target : Vec 4}
    (gaps : ∀ index, planeGap target index = 0 → planeGap source index = 0)
    {left right : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (same : conjugate left (diagonalPart target) = conjugate right (diagonalPart target)) :
    conjugate left (diagonalPart source) = conjugate right (diagonalPart source) := by
  have mat := congrArg Subtype.val same
  change left.val * (diagonalPart target).val * left.valᵀ =
    right.val * (diagonalPart target).val * right.valᵀ at mat
  apply Subtype.ext
  change left.val * (diagonalPart source).val * left.valᵀ =
    right.val * (diagonalPart source).val * right.valᵀ
  rw [diagonalPart, section_frame_diagonal, equal_conjugates_iff] at mat ⊢
  let relative := left.valᵀ * right.val
  ext row col
  have entry := congrArg (fun matrix : Mat => matrix row col) mat
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at entry ⊢
  change eigenvalues target row * relative row col = relative row col * eigenvalues target col at entry
  change eigenvalues source row * relative row col = relative row col * eigenvalues source col
  by_cases zero : relative row col = 0
  · rw [zero, mul_zero, zero_mul]
  · rw [mul_comm (relative row col)] at entry ⊢
    rw [block_refinement gaps row col (mul_right_cancel₀ zero entry)]

end Cartan.FoldedGapSpectralRecovery
