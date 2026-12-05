import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Cartan.FoldedMatrixCovariants

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def diagonal (first second : ℝ) : Mat := frameMatrix !₂[first, second, 0, 0, 0]

def spin (rotation : Rotation) (matrix : Mat) : Mat := rotation.val * matrix * rotation.valᵀ

def cubic (matrix : Mat) : ℝ := (3 * √6) * matrix.det

def quadratic (matrix : Mat) : Mat := √6 • (matrix * matrix) - (√6 / 3 : ℝ) • 1

def velocity (matrix : Mat) : Mat := quadratic matrix - cubic matrix • matrix

theorem diagonal_combination (left right first second third fourth : ℝ) :
    left • diagonal first second + right • diagonal third fourth =
      diagonal (left * first + right * third) (left * second + right * fourth) := by
  ext row col
  fin_cases row <;> fin_cases col <;> norm_num [diagonal, frameMatrix] <;> ring

theorem diagonal_scale (scalar first second : ℝ) :
    scalar • diagonal first second = diagonal (scalar * first) (scalar * second) := by
  simpa using diagonal_combination scalar 0 first second 0 0

theorem spin_scale (rotation : Rotation) (scalar : ℝ) (matrix : Mat) :
    spin rotation (scalar • matrix) = scalar • spin rotation matrix := by
  simp [spin]

theorem cubic_spin (rotation : Rotation) (matrix : Mat) :
    cubic (spin rotation matrix) = cubic matrix := by
  simp [cubic, spin, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp rotation.property).2]

theorem quadratic_spin (rotation : Rotation) (matrix : Mat) :
    quadratic (spin rotation matrix) = spin rotation (quadratic matrix) := by
  have orth := (Matrix.mem_specialOrthogonalGroup_iff.mp rotation.property).1
  have left := (Matrix.mem_orthogonalGroup_iff' _ _).mp orth
  have right := (Matrix.mem_orthogonalGroup_iff _ _).mp orth
  have square : spin rotation matrix * spin rotation matrix = spin rotation (matrix * matrix) := by
    simp only [spin, mul_assoc]
    rw [← mul_assoc rotation.valᵀ rotation.val, left, one_mul]
  unfold quadratic
  rw [square]
  simp [spin, mul_sub, sub_mul, right]

theorem velocity_spin (rotation : Rotation) (matrix : Mat) :
    velocity (spin rotation matrix) = spin rotation (velocity matrix) := by
  simp only [velocity, cubic_spin, quadratic_spin]
  simp [spin, mul_sub, sub_mul]

theorem cubic_diagonal (label : ℝ) :
    cubic (diagonal (Real.cos label) (Real.sin label)) = Real.sin (3 * label) := by
  rw [Real.sin_three_mul]
  norm_num [cubic, diagonal, frameMatrix, Matrix.det_fin_three]
  ring_nf
  norm_num [show (√6 : ℝ) ^ 4 = 36 by calc
    (√6 : ℝ) ^ 4 = (√6 ^ 2) ^ 2 := by ring
    _ = 36 := by norm_num]
  linear_combination 3 * Real.sin label * (Real.sin_sq_add_cos_sq label)

theorem quadratic_diagonal (label : ℝ) :
    quadratic (diagonal (Real.cos label) (Real.sin label)) =
      diagonal (Real.sin (2 * label)) (Real.cos (2 * label)) := by
  have identity : (1 : ℝ) = Real.cos label ^ 2 + Real.sin label ^ 2 :=
    (Real.cos_sq_add_sin_sq label).symm
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [quadratic, diagonal, frameMatrix, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply] <;>
    ring_nf <;> norm_num [show (√6 : ℝ) ^ 3 = 6 * √6 by rw [pow_succ]; norm_num] <;>
    rw [show Real.cos label ^ 2 = 1 - Real.sin label ^ 2 by linarith] <;>
    ring

theorem velocity_diagonal (label : ℝ) :
    velocity (diagonal (Real.cos label) (Real.sin label)) =
      Real.cos (3 * label) • diagonal (-Real.sin label) (Real.cos label) := by
  have angles : 2 * label = 3 * label - label := by ring
  rw [velocity, quadratic_diagonal, cubic_diagonal, sub_eq_iff_eq_add,
    diagonal_combination, angles, Real.sin_sub, Real.cos_sub]
  congr 1 <;> ring

theorem combine_rotated (rotation : Rotation) (label radial transverse : ℝ) :
    let unit := spin rotation (diagonal (Real.cos label) (Real.sin label))
    radial • unit + transverse • velocity unit = spin rotation (diagonal
      (Real.cos label * radial - Real.sin label * Real.cos (3 * label) * transverse)
      (Real.sin label * radial + Real.cos label * Real.cos (3 * label) * transverse)) := by
  dsimp only
  rw [velocity_spin, velocity_diagonal, ← spin_scale, ← spin_scale, smul_smul]
  have add (first second : Mat) : spin rotation first + spin rotation second =
      spin rotation (first + second) := by simp [spin, mul_add, add_mul]
  rw [add, diagonal_combination]
  congr 2 <;> ring

end Cartan.FoldedMatrixCovariants
