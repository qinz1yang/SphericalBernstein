import Cartan.Lib.OuterBufferedRayProjection
import Cartan.Lib.FoldedGateSheetLimits

noncomputable section

open Set Metric Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.OffBindingPhysicalAxes

open Cylinder Round FoldedPhysicalRayReadout OuterBufferedRayProjection FoldedSheetOrbitLocalization

def clock {dim : ℕ} (vec : Vec dim) := Real.arsinh ‖vec‖
def weight {dim : ℕ} (vec : Vec dim) := warp (clock vec)
def pack {dim : ℕ} (vec : Vec dim) (angle : Vec 6) := join (weight vec • vec) (weight vec • angle)
def ratio {dim : ℕ} (point : Vec (dim + 6)) := ‖nonaxial dim point‖⁻¹ • axialPart dim point
def angular {dim : ℕ} (point : Vec (dim + 6)) := direction (nonaxial dim point)

theorem weight_pos {dim : ℕ} (vec : Vec dim) : 0 < weight vec := warp_pos _

theorem weight_smooth (dim : ℕ) : ContDiff ℝ ∞ (@weight dim) := by
  have eqn : ∀ vec : Vec dim, weight vec = (√(1 + ‖vec‖ ^ 2))⁻¹ := fun vec => by
    simp only [weight, clock, warp, Real.cosh_arsinh]
  simp_rw [funext eqn]
  exact ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun vec => by positivity)).inv
    (fun vec => by positivity)

theorem pack_unit {dim : ℕ} (vec : Vec dim) {angle : Vec 6} (unit : ‖angle‖ = 1) : ‖pack vec angle‖ = 1 := by
  have time : Real.tanh (clock vec) = ‖vec‖ * weight vec := by
    simp only [clock, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, weight, warp, div_eq_mul_inv]
  have part := norm_join_sq' (weight vec • vec) (weight vec • angle)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos vec), unit, mul_one] at part
  have sphere := warp_sq_add_tanh_sq (clock vec)
  rw [time] at sphere
  change weight vec ^ 2 + _ = 1 at sphere
  change ‖join _ _‖ = 1
  nlinarith [norm_nonneg (pack vec angle), show 0 ≤ ‖join (weight vec • vec) (weight vec • angle)‖ from norm_nonneg _]

theorem pack_read {dim : ℕ} (vec : Vec dim) {angle : Vec 6} (unit : ‖angle‖ = 1) :
    nonaxial dim (pack vec angle) ≠ 0 ∧ ratio (pack vec angle) = vec ∧ angular (pack vec angle) = angle := by
  have pos := weight_pos vec
  have size : ‖nonaxial dim (pack vec angle)‖ = weight vec := by
    simp [pack, nonaxial_join', norm_smul, unit, abs_of_pos pos]
  refine ⟨norm_ne_zero_iff.mp (size.trans_ne pos.ne'), ?_, ?_⟩
  · rw [ratio, size, pack, axialPart_join', smul_smul, inv_mul_cancel₀ pos.ne', one_smul]
  · rw [angular, direction, size, pack, nonaxial_join', smul_smul, inv_mul_cancel₀ pos.ne', one_smul]

theorem ratio_smooth {dim : ℕ} {point : Vec (dim+6)} (nz : nonaxial dim point ≠ 0) : ContDiffAt ℝ ∞ ratio point :=
  (((nonaxialL dim).contDiff.contDiffAt.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul
    (axialPartL dim).contDiff.contDiffAt

theorem angular_smooth {dim : ℕ} {point : Vec (dim+6)} (nz : nonaxial dim point ≠ 0) : ContDiffAt ℝ ∞ angular point :=
  FoldedRoundSectionRegularity.direction_smooth (nonaxialL dim).contDiff.contDiffAt nz

theorem pack_location {dim : ℕ} (positive : 1 ≤ dim) (vec : Vec dim) : ∃ axis : Vec dim,
    ‖axis‖ = 1 ∧ ∀ angle, pack vec angle = location (clock vec) angle axis := by
  obtain ⟨axis, unit, radial⟩ : ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ‖vec‖ • axis = vec := by
    by_cases zero : vec = 0
    · exact ⟨Round.axis (⟨0, by omega⟩ : Fin dim), by simp [Round.axis], by simp [zero]⟩
    · exact ⟨direction vec, NormedSpace.norm_normalize zero,
        by simp [direction, smul_smul, norm_ne_zero_iff.mpr zero]⟩
  refine ⟨axis, unit, fun angle => ?_⟩
  have step : Real.tanh (clock vec) = weight vec * ‖vec‖ := by
    simp [weight, clock, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, mul_comm]
  simp only [pack, location, step, mul_smul, radial, weight, warp]

theorem sphere_inverse {dim : ℕ} (point : Sphere (dim+5)) (pos : 0 < pointRadius point) :
    pack (ratio point.val) (angular point.val) = point.val := by
  let radius := pointRadius point
  have pos' : 0 < radius := pos
  have size : ‖ratio point.val‖ = ‖axialPart dim point.val‖ / radius := by
    simp only [ratio, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]; rfl
  have part := norm_partition point
  change _ + radius ^ 2 = 1 at part
  have cosine : Real.cosh (clock (ratio point.val)) = radius⁻¹ := by
    rw [clock, size, Real.cosh_arsinh]
    rw [show 1 + (‖axialPart dim point.val‖ / radius)^2 = (radius⁻¹)^2 by field_simp; linarith only [part]]
    exact Real.sqrt_sq (by positivity)
  have weightEq : weight (ratio point.val) = radius := by rw [weight, warp, cosine, inv_inv]
  rw [pack, weightEq]
  simp only [ratio, angular, direction, smul_smul]
  change join ((radius * radius⁻¹) • _) ((radius * radius⁻¹) • _) = _
  rw [mul_inv_cancel₀ pos'.ne', one_smul, one_smul, join_axialPart_nonaxial']

theorem sphere_projection {dim : ℕ} (positive : 1 ≤ dim) (point : Sphere (dim+5)) (pos : 0 < pointRadius point) :
    project point = (clock (ratio point.val), angular point.val) := by
  obtain ⟨axis, unit, eqn⟩ := pack_location positive (ratio point.val)
  unfold project
  conv_lhs => rw [← sphere_inverse point pos, eqn, projection_location unit]
  rw [abs_of_nonneg (show 0 ≤ clock (ratio point.val) from Real.arsinh_nonneg_iff.mpr (norm_nonneg _))]

theorem positive_of_off_binding {dim : ℕ} {point : Sphere (dim+5)}
    (off : point ∉ FoldedGateSheetLimits.binding dim) : 0 < pointRadius point := by
  apply norm_pos_iff.mpr
  intro zero
  apply off
  let tail := (split 5 1).trans (.withLpProdCongr 2 frame lastCoord)
  change tail ((split dim 6) point.val).snd = 0
  rw [← join_axialPart_nonaxial' point.val, Polar.split_join_blocks]
  change tail (nonaxial dim point.val) = 0
  rw [zero, map_zero]

end Cartan.OffBindingPhysicalAxes
