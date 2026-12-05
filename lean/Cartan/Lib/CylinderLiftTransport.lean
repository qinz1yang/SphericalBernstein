import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.RoundMeanOrthonormalTrace

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.Cylinder

open Cartan.Round

variable {dim : ℕ} {point vel normal : Space 7} {direction : Space dim}

def transport (point : Space 7) (direction : Space dim) (vec : Space 7) : Space (dim + 6) :=
  join ((warp (axial point) * axial vec) • direction)
    (horizontal vec - (Real.tanh (axial point) * axial vec) • horizontal point)

def liftAt (point : Space 7) (direction : Space dim) := location (axial point) (horizontal point) direction

theorem liftAt_norm (hp : ‖horizontal point‖ = 1) (hd : ‖direction‖ = 1) : ‖liftAt point direction‖ = 1 := by
  have h := join_inner (Real.tanh (axial point) • direction) (Real.tanh (axial point) • direction)
    (warp (axial point) • horizontal point) (warp (axial point) • horizontal point)
  change ⟪liftAt point direction, liftAt point direction⟫_ℝ = _ at h
  simp only [real_inner_self_eq_norm_sq, norm_smul, hp, hd, mul_one, Real.norm_eq_abs, sq_abs] at h
  nlinarith [warp_sq_add_tanh_sq (axial point), norm_nonneg (liftAt point direction)]

theorem transport_inner {other : Space 7} (hp : ‖horizontal point‖ = 1) (hd : ‖direction‖ = 1)
    (hv : ⟪horizontal vel, horizontal point⟫_ℝ = 0) (hw : ⟪horizontal other, horizontal point⟫_ℝ = 0) :
    ⟪transport point direction vel, transport point direction other⟫_ℝ = ⟪vel, other⟫_ℝ := by
  rw [transport, transport, join_inner, inner_horizontal_axial vel other]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, hd, real_inner_comm (horizontal other) (horizontal point), hv, hw,
    one_pow, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
  linear_combination axial vel * axial other * warp_sq_add_tanh_sq (axial point)

theorem position_transport (hp : ‖horizontal point‖ = 1) (hd : ‖direction‖ = 1)
    (hv : ⟪horizontal vel, horizontal point⟫_ℝ = 0) :
    ⟪liftAt point direction, transport point direction vel⟫_ℝ = 0 := by
  rw [liftAt, location, transport, join_inner]
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (horizontal vel) (horizontal point), hv, hd, hp, one_pow, mul_one]
  ring

theorem fiber_transport {fiber : Space dim} (hf : ⟪fiber, direction⟫_ℝ = 0) :
    ⟪join fiber (0 : Space 6), transport point direction vel⟫_ℝ = 0 := by
  simp [transport, join_inner, real_inner_smul_right, hf]

theorem fiber_position {fiber : Space dim} (hf : ⟪fiber, direction⟫_ℝ = 0) :
    ⟪join fiber (0 : Space 6), liftAt point direction⟫_ℝ = 0 := by
  simp [liftAt, location, join_inner, real_inner_smul_right, hf]

theorem inner_ambientGradient (equation : Space 7 → ℝ) (pos vec : Space 7) :
    ⟪vec, (WithLp.toLp 2 (first equation pos) : Space 7)⟫_ℝ = fderiv ℝ equation pos vec := by
  rw [← derivative_frame_expansion (fderiv ℝ equation pos) vec]
  simp only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp, first, smul_eq_mul, mul_comm]

theorem productGradient_radial (equation : Space 7 → ℝ) (hp : ‖horizontal point‖ = 1) :
    ⟪horizontal (productGradient equation point), horizontal point⟫_ℝ = 0 := by
  let rad := appendReal (horizontal point) 0
  have hr : ⟪rad, rad⟫_ℝ = 1 := by
    rw [inner_horizontal_axial]; simp [rad, horizontal_appendReal, axial_appendReal, hp]
  have hz : ⟪productGradient equation point, rad⟫_ℝ = 0 := by
    simp only [productGradient, ← show rad = appendReal (horizontal point) 0 from rfl, inner_sub_left,
      real_inner_smul_left, hr, mul_one, sub_self]
  rw [inner_horizontal_axial] at hz
  simpa [rad, horizontal_appendReal, axial_appendReal] using hz

theorem productGradient_orthogonal (equation : Space 7 → ℝ)
    (hv : ⟪horizontal vel, horizontal point⟫_ℝ = 0) (he : fderiv ℝ equation point vel = 0) :
    ⟪vel, productGradient equation point⟫_ℝ = 0 := by
  simp only [productGradient, inner_sub_right, real_inner_smul_right, inner_ambientGradient, he]
  rw [inner_horizontal_axial vel (appendReal ..), horizontal_appendReal, axial_appendReal, hv]
  simp

end Cartan.Cylinder
