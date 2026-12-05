import Cartan.Lib.AngularForcingMeasure
import Cartan.Lib.CylinderLevelGradientCoordinates

noncomputable section

open scoped InnerProductSpace

namespace Cartan.AngularResidualVelocity

open Cartan.Round Cartan.Axial

def angularVelocity (normal : Space 7 → Space 7) (point : Space 7) (speed : ℝ) : Space 7 :=
  (speed * ‖horizontal point‖ / ‖sliceProjection normal point‖) • appendReal (sliceProjection normal point) 0

theorem angularDisplace_expansion (normal : Space 7 → Space 7) (point : Space 7) (height : ℝ) :
    angularDisplace normal point height = point + (Real.cos height - 1) • appendReal (horizontal point) 0 +
      (Real.sin height * ‖horizontal point‖ / ‖sliceProjection normal point‖) •
        appendReal (sliceProjection normal point) 0 := by
  apply PiLp.ext
  intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · simp only [angularDisplace, appendReal, axial, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp,
      Fin.snoc_last, smul_eq_mul, mul_zero, add_zero]
  · simp [angularDisplace, appendReal, horizontal, PiLp.add_apply, PiLp.smul_apply, Fin.snoc_castSucc]
    ring

theorem hasDerivAt_angularDisplace (normal : Space 7 → Space 7) (point : Space 7) (speed : ℝ) :
    HasDerivAt (fun time : ℝ => angularDisplace normal point (time * speed))
      (angularVelocity normal point speed) 0 := by
  simp_rw [angularDisplace_expansion]
  have height := (hasDerivAt_id (0 : ℝ)).mul_const speed
  have horizontalRate := (height.cos.sub_const 1).smul_const (appendReal (horizontal point) 0)
  have sliceRate := (((height.sin.mul_const ‖horizontal point‖).div_const ‖sliceProjection normal point‖).smul_const
    (appendReal (sliceProjection normal point) 0))
  simpa only [Pi.add_def, id_eq, zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul,
    zero_add, one_mul, angularVelocity] using ((hasDerivAt_const (0 : ℝ) point).add horizontalRate).add sliceRate

theorem sliceProjection_orthogonal (normal : Space 7 → Space 7) (point : Space 7) :
    ⟪sliceProjection normal point, angleAt point⟫_ℝ = 0 := by
  by_cases zero : horizontal point = 0
  · simp [sliceProjection, angleAt, zero]
  have unit : ‖angleAt point‖ = 1 := by
    simp [angleAt, norm_smul, norm_ne_zero_iff.mpr zero]
  simp [sliceProjection, inner_sub_left, real_inner_smul_left, unit]

theorem sliceProjection_normal (normal : Space 7 → Space 7) (point : Space 7) :
    ⟪sliceProjection normal point, horizontal (normal point)⟫_ℝ = ‖sliceProjection normal point‖ ^ 2 := by
  calc
    _ = ⟪sliceProjection normal point, sliceProjection normal point +
          ⟪horizontal (normal point), angleAt point⟫_ℝ • angleAt point⟫_ℝ := by
      simp [sliceProjection]
    _ = _ := by simp [inner_add_right, real_inner_smul_right, sliceProjection_orthogonal]

theorem angularVelocity_normal (normal : Space 7 → Space 7) (point : Space 7) (speed : ℝ) :
    ⟪angularVelocity normal point speed, normal point⟫_ℝ =
      ‖horizontal point‖ * ‖sliceProjection normal point‖ * speed := by
  rw [angularVelocity, real_inner_smul_left, real_inner_comm, Cartan.Cylinder.inner_append_zero,
    real_inner_comm, sliceProjection_normal]
  by_cases zero : ‖sliceProjection normal point‖ = 0
  · simp [zero]
  · field_simp

theorem angularVelocity_horizontal (normal : Space 7 → Space 7) (point : Space 7) (speed : ℝ) :
    axial (angularVelocity normal point speed) = 0 := by
  simp only [angularVelocity, axial, appendReal, PiLp.smul_apply, WithLp.ofLp_toLp, Fin.snoc_last, smul_eq_mul, mul_zero]

theorem angularVelocity_radial (normal : Space 7 → Space 7) (point : Space 7) (speed : ℝ) :
    ⟪angularVelocity normal point speed, point⟫_ℝ = 0 := by
  have radius : ‖horizontal point‖ • angleAt point = horizontal point := by
    by_cases zero : horizontal point = 0
    · simp [zero, angleAt]
    · simp [angleAt, smul_smul, norm_ne_zero_iff.mpr zero]
  rw [angularVelocity, real_inner_smul_left, real_inner_comm, Cartan.Cylinder.inner_append_zero,
    real_inner_comm, ← radius, real_inner_smul_right, sliceProjection_orthogonal, mul_zero, mul_zero]

end Cartan.AngularResidualVelocity
