import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Real Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace Cartan.TransverseRayEstimates

open Round

theorem buffer_lt_radius : (9 / 500 : ℝ) < arctan (1 / 49) := by
  let buffer : ℝ := 9 / 500
  have small : -(π / 2) < buffer ∧ buffer < π / 2 := by dsimp [buffer]; constructor <;> linarith [Real.pi_gt_three]
  change buffer < _
  rw [← arctan_tan small.1 small.2, arctan_lt_arctan_iff]
  rw [tan_eq_sin_div_cos, div_lt_iff₀ (cos_pos_of_mem_Ioo small)]
  have hs := Real.sin_le (show 0 ≤ buffer by norm_num [buffer])
  have hc := Real.one_sub_sq_div_two_le_cos (x := buffer)
  dsimp [buffer] at *
  linarith

theorem parallel_rate_bound {amb : ℕ} {angle : ℝ} (small : |angle| ≤ 9 / 500)
    {positionRate normalRate : Vec amb} (shape : ‖normalRate‖ ≤ 48 * ‖positionRate‖) :
    ‖normalDirection positionRate normalRate angle‖ ≤ 398 * ‖normalPoint positionRate normalRate angle‖ := by
  have hs : |sin angle| ≤ 9 / 500 := Real.abs_sin_le_abs.trans small
  have hc : (999 / 1000 : ℝ) ≤ cos angle := by
    have square := (sq_le_sq₀ (abs_nonneg angle) (by norm_num : 0 ≤ (9/500 : ℝ))).mpr small
    rw [sq_abs] at square
    linarith [Real.one_sub_sq_div_two_le_cos (x := angle)]
  have hc' : |cos angle| = cos angle := abs_of_pos (by linarith)
  have upper := norm_add_le (-(sin angle) • positionRate) (cos angle • normalRate)
  have lower := norm_sub_le (normalPoint positionRate normalRate angle) (sin angle • normalRate)
  rw [show normalPoint positionRate normalRate angle - sin angle • normalRate = cos angle • positionRate by simp [normalPoint]] at lower
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, hc'] at upper lower
  change ‖-(sin angle) • positionRate + cos angle • normalRate‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg positionRate),
    mul_le_mul_of_nonneg_right hs (norm_nonneg normalRate),
    mul_le_mul_of_nonneg_right hc (norm_nonneg positionRate),
    mul_le_mul_of_nonneg_right (Real.cos_le_one angle) (norm_nonneg normalRate), norm_nonneg positionRate]

theorem frame_inner {amb : ℕ} {position normal : Vec amb} (unitP : ‖position‖ = 1)
    (unitN : ‖normal‖ = 1) (orth : ⟪position, normal⟫_ℝ = 0) (angle : ℝ) :
    ‖normalDirection position normal angle‖ = 1 ∧
    ⟪normalPoint position normal angle, normalDirection position normal angle⟫_ℝ = 0 := by
  have reverse := (real_inner_comm position normal).trans orth
  constructor
  · have eqn : normalDirection position normal angle = normalPoint normal (-position) angle := by
      simp [normalPoint, normalDirection, add_comm]
    rw [eqn]
    apply NormalTube.norm_normalPoint unitN (by simpa) (by simp [reverse])
  · simp [normalPoint, normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, orth, reverse, unitP, unitN] <;> ring

theorem tangent_orthogonal {amb : ℕ} {position normal positionRate normalRate : Vec amb}
    (pp : ⟪position, positionRate⟫_ℝ = 0) (pn : ⟪position, normalRate⟫_ℝ = 0)
    (np : ⟪normal, positionRate⟫_ℝ = 0) (nn : ⟪normal, normalRate⟫_ℝ = 0) (angle : ℝ) :
    ⟪normalDirection position normal angle, normalPoint positionRate normalRate angle⟫_ℝ = 0 := by
  simp [normalPoint, normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, pp, pn, np, nn]

theorem hasDerivAt_point {amb : ℕ} {position normal : ℝ → Vec amb} {height : ℝ → ℝ}
    {time speed : ℝ} {positionRate normalRate : Vec amb}
    (dp : HasDerivAt position positionRate time) (dn : HasDerivAt normal normalRate time)
    (dh : HasDerivAt height speed time) : HasDerivAt
      (fun t => normalPoint (position t) (normal t) (height t))
      (normalPoint positionRate normalRate (height time) + speed • normalDirection (position time) (normal time) (height time)) time := by
  convert (dh.cos.smul dp).add (dh.sin.smul dn) using 1 <;> try rfl
  unfold normalPoint normalDirection
  simp only [smul_add,smul_smul,neg_smul,smul_neg,mul_comm,neg_mul,mul_neg]
  abel

theorem hasDerivAt_direction {amb : ℕ} {position normal : ℝ → Vec amb} {height : ℝ → ℝ}
    {time speed : ℝ} {positionRate normalRate : Vec amb}
    (dp : HasDerivAt position positionRate time) (dn : HasDerivAt normal normalRate time)
    (dh : HasDerivAt height speed time) : HasDerivAt
      (fun t => normalDirection (position t) (normal t) (height t))
      (normalDirection positionRate normalRate (height time) - speed • normalPoint (position time) (normal time) (height time)) time := by
  convert (dh.sin.neg.smul dp).add (dh.cos.smul dn) using 1 <;> try rfl
  unfold normalPoint normalDirection
  simp only [Pi.neg_apply,smul_add,smul_smul,sub_eq_add_neg,neg_smul,smul_neg,mul_comm,neg_mul,mul_neg]
  abel

end Cartan.TransverseRayEstimates
