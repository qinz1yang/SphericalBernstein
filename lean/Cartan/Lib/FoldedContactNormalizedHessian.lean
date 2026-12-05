import Cartan.Lib.FoldedFittedCenterHessian
import Cartan.Spec.folded_chamber_contact_fiber_identity
import Cartan.Spec.folded_chamber_zero_fiber_hessian

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedContactNormalizedHessian

open FoldedChamberHessianFiber FoldedContactGram

theorem density_normalized (sl : Slice) (speedZ angle radial angular : ℝ) :
    FoldedContactFiber.density sl speedZ angle radial angular = massRatio sl *
      (Fiber.mk sl.curv sl.speed (speedZ / sl.length)).density angle (normalizedSlope sl radial angular) := by
  let meridian := FoldedContactFiber.stretch (sl.curv 0) angle
  let ratio := Real.sqrt (1 + sl.speed ^ 2)
  let vel := radial - sl.drift * angular
  have pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  have hr : ratio * (vel / ratio) = vel := by field_simp
  have mixed : Real.sin angle * (speedZ / sl.length) * (angular / sl.length / meridian) =
      Real.sin angle * (speedZ * angular / (sl.length ^ 2 * meridian)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  change sl.jac * FoldedContactFiber.jacobian sl.curv angle * Real.sqrt
      (1 + (angular / (sl.length * meridian)) ^ 2 + (sl.speed + vel + Real.sin angle *
        (speedZ * angular / (sl.length ^ 2 * meridian))) ^ 2) = sl.jac * ratio *
      (FoldedContactFiber.jacobian sl.curv angle * Real.sqrt (1 + (angular / sl.length / meridian) ^ 2 +
        (sl.speed + ratio * (vel / ratio) + Real.sin angle * (speedZ / sl.length) *
        (angular / sl.length / meridian)) ^ 2) / ratio)
  rw [hr, mixed, div_div]
  field_simp

theorem contact_identity : Spec.folded_chamber_contact_fiber_identity := by
  intro param points _ regular time label hl
  let strip := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 6)
  have near : strip ∈ 𝓝 (time,label) := (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hl⟩
  have smooth := (regular.1 (time,label) ⟨mem_univ _,hl⟩).contDiffAt near
  have unit : ∀ᶠ arg : ℝ × ℝ in 𝓝 (time,label), ‖points arg.1 arg.2‖ = 1 :=
    eventually_of_mem near fun arg h => (regular.2 arg.1 arg.2 h.2).1
  obtain ⟨_, length, gaps⟩ := regular.2 time label hl
  have fr := FoldedContactRegularFrame.of_regular param smooth unit (norm_pos_iff.mp length)
  have cs : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hl.1, Real.pi_pos], by linarith [hl.2]⟩
  dsimp only
  intro angle stretches radial angular
  rw [density_eq fr (fun index => (gaps index).ne') cs.ne' (stretches 0), density_normalized]
  exact (mul_assoc ..).symm

theorem zero_hessian : Spec.folded_chamber_zero_fiber_hessian := by
  intro fiber value direction
  let sl : Slice := ⟨0, 0, 1, 0, fiber.speed, fiber.curv, 1⟩
  let ratio := Real.sqrt (1 + fiber.speed ^ 2)
  let vel : Coords 2 := ![ratio * direction 1, direction 0]
  have pos : 0 < ratio := Real.sqrt_pos.mpr (by positivity)
  have sqr : ratio ^ 2 = 1 + fiber.speed ^ 2 := Real.sq_sqrt (by positivity)
  have hess := FoldedContactFiber.center_hessian sl fiber.gradient vel value (by norm_num [sl])
  have normalization (amp : ℝ) : FoldedContactFiber.density sl fiber.gradient (amp * value)
      (amp * vel 0) (amp * vel 1) = ratio * fiber.density (amp * value) (amp • direction) := by
    rw [density_normalized]
    have cov : normalizedSlope sl (amp * vel 0) (amp * vel 1) = amp • direction := by
      ext index
      fin_cases index
      · simp [normalizedSlope, sl, vel, PiLp.smul_apply]
      · change (amp * (ratio * direction 1) - 0 * _) / ratio = amp * direction 1
        field_simp
        ring
    rw [cov]
    simp [massRatio, sl, ratio]
  have line : (fun amp => FoldedContactFiber.density sl fiber.gradient (amp * value) (amp * vel 0) (amp * vel 1)) =
      (fun amp => ratio * fiber.density (0 + amp * value) (0 + amp • direction)) := by
    funext amp; simpa only [zero_add] using normalization amp
  rw [line, deriv_const_mul_field', deriv_const_mul_field] at hess
  change ratio * fiber.hessian 0 0 value direction = _ at hess
  have normEq : ‖direction‖ ^ 2 = direction 0 ^ 2 + direction 1 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change fiber.hessian 0 0 value direction = _
  dsimp only
  rw [normEq]
  apply mul_left_cancel₀ pos.ne'
  rw [hess]
  simp only [CylinderBranchJetBounds.jetDensity, sl, vel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, one_mul, zero_mul, sub_zero, add_zero, one_pow, ← sqr]
  simp only [Real.sqrt_sq pos.le]
  field_simp [pos.ne']
  ring

end Cartan.FoldedContactNormalizedHessian
