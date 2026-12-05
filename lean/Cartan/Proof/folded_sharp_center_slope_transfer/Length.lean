import Cartan.Proof.angular_graph_center_differential_bound.Ray
import Cartan.Defs

noncomputable section

open scoped InnerProductSpace

namespace Cartan.FoldedSharpMeridianTransfer

private theorem product_length (clock : ℝ) (motion : Vec 3) :
    AngularCylinder.length (clock, motion) = Real.sqrt (clock ^ 2 + ‖motion‖ ^ 2) := by
  simp [AngularCylinder.length, AngularCylinder.pairing, pow_two]

theorem length_on_frame {center normal along motion normalMotion : Vec 3}
    {speed curvature gradient clock slide angle heightVel : ℝ}
    (centerUnit : ‖center‖ = 1) (normalUnit : ‖normal‖ = 1) (alongUnit : ‖along‖ = 1)
    (centerNormal : ⟪center, normal⟫_ℝ = 0) (centerAlong : ⟪center, along⟫_ℝ = 0)
    (normalAlong : ⟪normal, along⟫_ℝ = 0)
    (motionEq : motion = (clock * speed) • normal + slide • along)
    (normalEq : normalMotion = (-(clock * speed)) • center +
      (-(curvature * slide) - clock * gradient) • along)
    (shapeBound : |curvature| ≤ 12) (gradientBound : |gradient| ≤ 12)
    (angleBound : |angle| ≤ 1 / 2 ^ 23) :
    Real.sqrt (clock ^ 2 + ‖Real.cos angle • motion + Real.sin angle • normalMotion +
      heightVel • ((-Real.sin angle) • center + Real.cos angle • normal)‖ ^ 2) ≤
      (1 + 24 / 2 ^ 23) * Real.sqrt ((1 + speed ^ 2) * clock ^ 2 + slide ^ 2) + |heightVel| := by
  have motionAlong : ⟪motion, along⟫_ℝ = slide := by
    simp [motionEq, inner_add_left, real_inner_smul_left, normalAlong, alongUnit]
  have motionNormal : ⟪motion, normal⟫_ℝ = clock * speed := by
    have ortho : ⟪along, normal⟫_ℝ = 0 := (real_inner_comm ..).trans normalAlong
    simp [motionEq, inner_add_left, real_inner_smul_left, ortho, normalUnit]
  have motionPerp : ⟪motion, center⟫_ℝ = 0 := by
    rw [real_inner_comm, motionEq]; simp [inner_add_right, real_inner_smul_right, centerNormal, centerAlong]
  have slideLe : |slide| ≤ ‖motion‖ := by
    simpa only [motionAlong, alongUnit, mul_one] using abs_real_inner_le_norm motion along
  have residual : normalMotion + ⟪motion, normal⟫_ℝ • center =
      (-(curvature * slide) - clock * gradient) • along := by
    rw [normalEq, motionNormal, neg_smul]; abel
  have residualBound : ‖normalMotion + ⟪motion, normal⟫_ℝ • center‖ ≤ 12 * (‖motion‖ + |clock|) := by
    rw [residual, norm_smul, Real.norm_eq_abs, alongUnit, mul_one, sub_eq_add_neg]
    have triangle := abs_add_le (-(curvature * slide)) (-(clock * gradient))
    simp only [abs_neg, abs_mul] at triangle
    linarith only [triangle, mul_le_mul shapeBound slideLe (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 12),
      mul_le_mul_of_nonneg_left gradientBound (abs_nonneg clock)]
  have motionSq : ‖motion‖ ^ 2 = (clock * speed) ^ 2 + slide ^ 2 := by
    rw [motionEq, norm_add_sq_real]
    simp [real_inner_smul_left, real_inner_smul_right, normalAlong, norm_smul,
      Real.norm_eq_abs, normalUnit, alongUnit, mul_pow]
  have estimate := AngularCylinder.CenterDifferential.graphLength center normal motion normalMotion
    clock angle heightVel 12 (1 / 2 ^ 23) centerUnit normalUnit centerNormal motionPerp
    (by norm_num) angleBound residualBound
  rw [product_length, product_length, motionSq,
    show clock ^ 2 + ((clock * speed) ^ 2 + slide ^ 2) = (1 + speed ^ 2) * clock ^ 2 + slide ^ 2 by ring] at estimate
  convert estimate using 1 <;> ring

end Cartan.FoldedSharpMeridianTransfer
