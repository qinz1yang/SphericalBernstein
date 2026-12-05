import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.ReflectedAxialLift

noncomputable section

open scoped InnerProductSpace ContDiff

namespace Cartan.MeridianNormalPairing

open Cartan.Round Cartan.Axial Cartan.Cylinder

def stretchLinear {dim : ℕ} (scale : ℝ) (direction : Space dim) : Space 7 →L[ℝ] Space (dim + 6) :=
  (joinCLM dim 6).comp (((Real.sqrt scale)⁻¹ • axialCLM).smulRight direction |>.prod horizontalCLM)

theorem stretchLinear_apply {dim : ℕ} (scale : ℝ) (direction : Space dim) (vec : Space 7) :
    stretchLinear scale direction vec = join ((axial vec / Real.sqrt scale) • direction) (horizontal vec) := by
  change joinCLM dim 6 (((Real.sqrt scale)⁻¹ * axial vec) • direction, horizontal vec) = _
  rw [joinCLM_apply, div_eq_inv_mul]

theorem stretch_pair {dim : ℕ} {scale : ℝ} (hs : 0 < scale) {direction : Space dim}
    (hd : ‖direction‖ = 1) (vec normal : Space 7) :
    ⟪stretchLinear scale direction vec, liftNormal scale normal direction⟫_ℝ =
      (normalLength scale (axial normal))⁻¹ * ⟪vec, normal⟫_ℝ := by
  rw [stretchLinear_apply, liftNormal, real_inner_smul_right, join_inner,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hd,
    inner_horizontal_axial vec normal]
  congr 1
  field_simp [(Real.sqrt_pos.mpr hs).ne'] <;> ring

theorem unit_lift {dim : ℕ} {scale : ℝ} (hs : 0 < scale) (hs' : scale ≤ 1)
    {normal : Space 7} (hn : ‖normal‖ = 1) {direction : Space dim} (hd : ‖direction‖ = 1) :
    ‖liftNormal scale normal direction‖ = 1 := by
  have decomp := inner_horizontal_axial normal normal
  simp only [real_inner_self_eq_norm_sq, hn, one_pow] at decomp
  have bound : axial normal ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖horizontal normal‖]
  have pos : 0 < 1 - (1 - scale) * axial normal ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr bound)]
  let num := join ((Real.sqrt scale * axial normal) • direction) (horizontal normal)
  have eqn : ‖num‖ ^ 2 = normalLength scale (axial normal) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, normalLength, Real.sq_sqrt pos.le]
    dsimp only [num]
    rw [join_inner, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hd, real_inner_self_eq_norm_sq]
    nlinarith [congrArg (fun val : ℝ => val * axial normal ^ 2) (Real.sq_sqrt hs.le)]
  have hlen : 0 < normalLength scale (axial normal) := Real.sqrt_pos.mpr pos
  have hnorm : ‖num‖ = normalLength scale (axial normal) := by nlinarith [norm_nonneg num]
  change ‖(normalLength scale (axial normal))⁻¹ • num‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen), hnorm, inv_mul_cancel₀ hlen.ne']

theorem weight_smooth {scale : ℝ} (hs : 0 < scale) (hs' : scale ≤ 1)
    {chart : Space 5 → Space 7} {base : Space 5} (hc : ContDiffAt ℝ ∞ chart base) :
    ContDiffAt ℝ ∞ (fun pos => (dilationLength scale (axial (chart pos)))⁻¹) base := by
  have coeff : 0 ≤ scale⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hs).mpr hs')
  have pos : 0 < 1 + (scale⁻¹ - 1) * axial (chart base) ^ 2 := by positivity
  have hy : ContDiffAt ℝ ∞ (fun pos => axial (chart pos)) base := axialCLM.contDiff.contDiffAt.comp base hc
  have rad : ContDiffAt ℝ ∞ (fun pos => 1 + (scale⁻¹ - 1) * axial (chart pos) ^ 2) base :=
    contDiffAt_const.add (contDiffAt_const.mul (hy.pow 2))
  exact (rad.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne'

end Cartan.MeridianNormalPairing
