import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphDiagonal

abbrev Rotation := specialOrthogonalGroup (Fin 3) ℝ

def plane (horizontal vertical : ℝ) : traceFree := frame !₂[horizontal, vertical, 0, 0, 0]

def circle (label : ℝ) := plane (Real.cos label) (Real.sin label)

theorem plane_values (horizontal vertical : ℝ) :
    (plane horizontal vertical).val = diagonal (Polar.eigenvalues !₂[horizontal, vertical, 0, 0]) :=
  Polar.section_frame_diagonal !₂[horizontal, vertical, 0, 0]

theorem plane_scale (scale horizontal vertical : ℝ) :
    plane (scale * horizontal) (scale * vertical) = scale • plane horizontal vertical := by
  unfold plane
  rw [← map_smul]
  congr 1
  ext index
  fin_cases index <;> simp

theorem plane_norm_sq (horizontal vertical : ℝ) :
    ‖plane horizontal vertical‖ ^ 2 = horizontal ^ 2 + vertical ^ 2 := by
  simp [plane, frame.norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

theorem circle_norm (label : ℝ) : ‖circle label‖ = 1 := by
  have eq := plane_norm_sq (Real.cos label) (Real.sin label)
  rw [add_comm, Real.sin_sq_add_cos_sq] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (eq.trans (by norm_num))

theorem rotate_scale (rotation : Rotation) (scale : ℝ) (matrix : traceFree) :
    conjugate rotation (scale • matrix) = scale • conjugate rotation matrix := by
  apply Subtype.ext
  change rotation.val * (scale • matrix.val) * rotation.valᵀ = scale • _
  rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem rotate_mul (outer inner : Rotation) (matrix : traceFree) :
    conjugate (outer * inner) matrix = conjugate outer (conjugate inner matrix) := by
  apply Subtype.ext
  change (outer.val * inner.val) * matrix.val * (outer.val * inner.val)ᵀ =
    outer.val * (inner.val * matrix.val * inner.valᵀ) * outer.valᵀ
  simp only [transpose_mul, Matrix.mul_assoc]

theorem rotate_one (matrix : traceFree) : conjugate 1 matrix = matrix := by
  apply Subtype.ext
  change (1 : Mat) * matrix.val * (1 : Mat)ᵀ = matrix.val
  simp

theorem source_matrix (beta label : ℝ) :
    frame !₂[(sourceSection beta label) 0, (sourceSection beta label) 1, 0, 0, 0] =
      Real.sin beta • circle label := plane_scale ..

end Cartan.FoldedGraphDiagonal
