import Cartan.Lib.FoldedGraphDiagonal
import Cartan.Lib.FoldedOrbitSymmetries
import Cartan.Lib.FoldedSliceFrame

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphTargets

open Folded FoldedGraphDiagonal Polar

theorem target_norm {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1)
    (sample : Vec 4) : ‖act rotation 1 (meridianPoint axis sample)‖ = ‖sample‖ := by
  rw [norm_polar_act]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [meridianPoint, (coordinates dim).symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖sample 2 • axis‖ ^ 2 + ‖WithLp.toLp 2 (plane (sample 0) (sample 1), sample 3)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖sample 2 • axis‖ ^ 2 + (‖plane (sample 0) (sample 1)‖ ^ 2 + ‖sample 3‖ ^ 2) = _
  rw [norm_smul, unit, mul_one, plane_norm_sq, FoldedSlice.norm4_sq]
  simp only [Real.norm_eq_abs, sq_abs]; ring

theorem target_equal {dim : ℕ} (first second : Rotation) (left right : Vec dim) (sample : Vec 4)
    (axisEq : sample 2 • left = sample 2 • right)
    (matrixEq : conjugate first (plane (sample 0) (sample 1)) =
      conjugate second (plane (sample 0) (sample 1))) :
    act first 1 (meridianPoint left sample) = act second 1 (meridianPoint right sample) := by
  apply (coordinates dim).injective
  simp only [coordinates_act, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec (sample 2 • left).ofLp) =
      WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec (sample 2 • right).ofLp)
    rw [axisEq]
  · apply WithLp.ofLp_injective 2
    exact Prod.ext matrixEq rfl

end Cartan.FoldedGraphTargets
