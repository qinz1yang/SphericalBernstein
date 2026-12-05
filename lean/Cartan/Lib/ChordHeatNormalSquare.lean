import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.ChordHeatKernelCalculus

noncomputable section

open Set
open scoped InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold Cartan.PhysicalChordGauge
open Cartan.ChordHeatAreaCalculus Cartan.ChordHeatKernelCalculus

namespace Cartan.ChordHeatNormalSquare

variable {amb half : ℕ} {surface : Set (Vec amb)}

theorem diagonal (half : ℕ) (anchor point direction : Vec amb) (scale : ℝ) :
    ⟪fderiv ℝ (gradientField half anchor scale) point direction, direction⟫_ℝ =
      kernel half anchor scale point * (⟪direction, point - anchor⟫_ℝ ^ 2 / (4 * scale ^ 2) -
        ‖direction‖ ^ 2 / (2 * scale)) := by
  have kernelJet := ((kernel_smooth half anchor scale 1).differentiable (by decide) point).hasFDerivAt
  have shift := (hasFDerivAt_id (𝕜 := ℝ) point).sub_const anchor
  have fieldJet := ((kernelJet.const_mul (-(1 / (2 * scale)))).smul shift).fderiv
  simp only [id_eq] at fieldJet
  change ⟪fderiv ℝ ((fun base => -(1 / (2 * scale)) * kernel half anchor scale base) •
    (fun base => base - anchor)) point direction, direction⟫_ℝ = _
  rw [fieldJet, kernel_space]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, gradientField, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (point - anchor) direction, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

theorem frame_orthonormal (surface : Set (Vec amb)) (point : Vec amb) :
    Orthonormal ℝ (tangentFrameT surface point) :=
  (stdOrthonormalBasis ℝ (tangentSpaceT surface point)).orthonormal.comp_linearIsometry
    (tangentSpaceT surface point).subtypeₗᵢ

theorem laplacian_trace (charts : ClosedCharts half surface) {point : Vec amb} (member : point ∈ surface)
    (anchor : Vec amb) (scale : ℝ) :
    testLaplacian surface (kernel half anchor scale) point = kernel half anchor scale point *
      ((∑ index, ⟪tangentFrameT surface point index, point - anchor⟫_ℝ ^ 2) / (4 * scale ^ 2) -
        half / scale - ⟪point - anchor, meanCurvatureT surface point⟫_ℝ / (2 * scale)) := by
  have unitLength := (frame_orthonormal surface point).norm_eq_one
  unfold testLaplacian
  simp only [hessian_field, diagonal, unitLength, one_pow, kernel_space,
    InnerProductSpace.toDual_apply_apply, gradientField, real_inner_smul_left,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, tangent_rank charts member, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem shifted_bessel (charts : ClosedCharts half surface) {point : Vec amb} (member : point ∈ surface)
    (chord : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    ∑ index, ⟪tangentFrameT surface point index, chord⟫_ℝ ^ 2 ≤
      ‖chord‖ ^ 2 + 2 * scale * ⟪chord, meanCurvatureT surface point⟫_ℝ +
        scale ^ 2 * ‖meanCurvatureT surface point‖ ^ 2 := by
  have normal index : ⟪tangentFrameT surface point index, meanCurvatureT surface point⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact mean_normal charts member _ (Subtype.coe_prop _)
  have bessel := (frame_orthonormal surface point).sum_inner_products_le (s := Finset.univ)
    (chord + scale • meanCurvatureT surface point)
  simpa [inner_add_right, real_inner_smul_right, normal, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, abs_of_pos pos, mul_pow, mul_assoc] using bessel

theorem heat_comparison (charts : ClosedCharts half surface) {curvature : ℝ}
    (bound : CurvatureBound surface curvature) {point : Vec amb} (member : point ∈ surface)
    (anchor : Vec amb) {scale : ℝ} (pos : 0 < scale) :
    testLaplacian surface (kernel half anchor scale) point - curvature / 4 * kernel half anchor scale point ≤
      speed half anchor scale point := by
  rw [laplacian_trace charts member anchor scale, speed]
  set mass := kernel half anchor scale point
  have massNonneg : 0 ≤ mass := (kernel_pos _ _ _ pos).le
  rw [mul_comm (curvature / 4) mass, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ massNonneg
  have square := (shifted_bessel charts member (point - anchor) pos).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (bound point member) (sq_nonneg scale)))
  set total := ∑ index, ⟪tangentFrameT surface point index, point - anchor⟫_ℝ ^ 2
  change total ≤ _ at square
  apply (mul_le_mul_iff_of_pos_right (show 0 < 4 * scale ^ 2 by positivity)).mp
  calc
    _ = total - 4 * scale * half - 2 * scale * ⟪point - anchor, meanCurvatureT surface point⟫_ℝ -
      scale ^ 2 * curvature := by field_simp; ring
    _ ≤ ‖point - anchor‖ ^ 2 - 4 * scale * half := by linarith
    _ = _ := by field_simp; ring

end Cartan.ChordHeatNormalSquare
