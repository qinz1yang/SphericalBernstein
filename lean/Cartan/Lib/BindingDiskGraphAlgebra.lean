import Cartan.Lib.BindingGateMatrixDisk
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Metric
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskGraphAlgebra

open Round BindingGateMatrixDisk

def radiusSq (matrix : Vec 5) (value : ℝ) := 1 - ‖matrix‖ ^ 2 - value ^ 2

def radialPair (matrix : Vec 5) (value : ℝ) (slope : Vec 5) := value - ⟪matrix, slope⟫_ℝ

def lengthSq (matrix : Vec 5) (value : ℝ) (slope : Vec 5) :=
  1 + ‖slope‖ ^ 2 - radialPair matrix value slope ^ 2

def tilt (matrix : Vec 5) (value : ℝ) (slope : Vec 5) :=
  slope + radialPair matrix value slope • matrix

def graphTrace (dim : ℕ) (matrix : Vec 5) (value : ℝ) (slope : Vec 5)
    (hessian : Vec 5 →L[ℝ] Vec 5) :=
  let tangent := tilt matrix value slope
  ((∑ index : Fin 5, ⟪hessian (axis index), axis index⟫_ℝ) - ⟪hessian matrix, matrix⟫_ℝ -
    ⟪hessian tangent, tangent⟫_ℝ / lengthSq matrix value slope +
    (dim + 4 : ℝ) * radialPair matrix value slope) / √(lengthSq matrix value slope)

theorem append_inner (matrix other : Vec 5) (value scalar : ℝ) :
    ⟪appendReal matrix value, appendReal other scalar⟫_ℝ = ⟪matrix, other⟫_ℝ + value * scalar := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_castSucc, appendReal,
    Fin.snoc_castSucc, Fin.snoc_last]

theorem append_sq (matrix : Vec 5) (value : ℝ) :
    ‖appendReal matrix value‖ ^ 2 = ‖matrix‖ ^ 2 + value ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, append_inner, real_inner_self_eq_norm_sq, sq value]

theorem lengthSq_pos {matrix : Vec 5} {value : ℝ} (inside : 0 < radiusSq matrix value)
    (slope : Vec 5) : 0 < lengthSq matrix value slope := by
  have bound := abs_real_inner_le_norm (appendReal matrix value) (appendReal (-slope) 1)
  have squared := sq_le_sq' ((neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (abs_nonneg _)) bound
  rw [sq_abs, mul_pow, append_sq, append_sq, append_inner, norm_neg, inner_neg_right, mul_one,
    one_pow] at squared
  unfold radiusSq at inside
  unfold lengthSq radialPair
  nlinarith [mul_pos inside (show 0 < 1 + ‖slope‖ ^ 2 by positivity)]

theorem graph_inside {dim : ℕ} {surface : FoldedGateImages.Surface dim} {radius slab : ℝ}
    {height : Vec 5 → ℝ} (graph : GraphOn surface radius slab height)
    (small : radius < 1 / 4) (short : slab < 1 / 4) {matrix : Vec 5}
    (member : matrix ∈ ball 0 radius) : 0 < radiusSq matrix (height matrix) := by
  have less := (mem_ball_zero_iff.mp member).trans small
  have vals := abs_le.mp (graph.values matrix member)
  have front : ‖matrix‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr less) (show 0 < 1 / 4 + ‖matrix‖ by positivity)]
  have back : (height matrix) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith [vals.1]) (by linarith [vals.2])
  unfold radiusSq
  linarith

theorem weight_cancellation (matrix : Vec 5) (value : ℝ) (slope : Vec 5) :
    value * lengthSq matrix value slope - ⟪matrix + value • slope, tilt matrix value slope⟫_ℝ =
      radialPair matrix value slope * radiusSq matrix value := by
  simp only [lengthSq, tilt, radialPair, radiusSq, inner_add_right, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm matrix slope]
  ring

end Cartan.BindingDiskGraphAlgebra
