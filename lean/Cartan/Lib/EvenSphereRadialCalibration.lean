import Cartan.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace Cartan.EvenSphereRadialCalibration

private def coordinate (radius : ℝ) : ℝ := (1 + radius ^ 2)⁻¹

private theorem radial_integral (dim : ℕ) (primitive slope : ℝ → ℝ)
    (derivative : ∀ value, HasDerivAt primitive (slope value) value)
    (identity : ∀ radius, slope (coordinate radius) * (-(2 * radius) / (1 + radius ^ 2) ^ 2) =
      radius ^ (dim - 1) * (2 / (1 + radius ^ 2)) ^ dim) :
    (∫ radius in Ioi (0 : ℝ), radius ^ (dim - 1) * (2 / (1 + radius ^ 2)) ^ dim) =
      primitive 0 - primitive 1 := by
  have coordDeriv (radius : ℝ) : HasDerivAt coordinate (-(2 * radius) / (1 + radius ^ 2) ^ 2) radius := by
    convert! ((((hasDerivAt_id radius).pow 2).const_add 1).inv (by dsimp; positivity)) using 1 <;>
      simp only [id_eq, Pi.pow_apply] <;> ring
  have coordLimit : Tendsto coordinate atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun radius : ℝ => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have deriv (radius : ℝ) : HasDerivAt (primitive ∘ coordinate)
      (radius ^ (dim - 1) * (2 / (1 + radius ^ 2)) ^ dim) radius :=
    identity radius ▸ (derivative _).comp radius (coordDeriv radius)
  have result := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun radius _ => deriv radius)
    (fun radius member => by have : 0 ≤ radius := le_of_lt member; positivity)
    ((derivative 0).continuousAt.tendsto.comp coordLimit)
  simpa [Function.comp_apply, coordinate] using result

private def primitiveEight (value : ℝ) := -128 *
  (value ^ 4 / 4 - 3 * value ^ 5 / 5 + 3 * value ^ 6 / 6 - value ^ 7 / 7)

private def primitiveTen (value : ℝ) := -512 *
  (value ^ 5 / 5 - 4 * value ^ 6 / 6 + 6 * value ^ 7 / 7 - 4 * value ^ 8 / 8 + value ^ 9 / 9)

theorem radial_eight : (∫ radius in Ioi (0 : ℝ), radius ^ 7 * (2 / (1 + radius ^ 2)) ^ 8) = 32 / 35 := by
  have derivative (value : ℝ) : HasDerivAt primitiveEight (-128 * value ^ 3 * (1 - value) ^ 3) value := by
    have base := hasDerivAt_id value
    convert! (((((base.pow 4).div_const 4).sub (((base.pow 5).const_mul 3).div_const 5)).add
      (((base.pow 6).const_mul 3).div_const 6)).sub ((base.pow 7).div_const 7)).const_mul (-128) using 1 <;>
      simp only [id_eq] <;> ring
  rw [radial_integral 8 primitiveEight _ derivative]
  · norm_num [primitiveEight]
  · intro radius
    dsimp [coordinate]
    field_simp
    <;> ring

theorem radial_ten : (∫ radius in Ioi (0 : ℝ), radius ^ 9 * (2 / (1 + radius ^ 2)) ^ 10) = 256 / 315 := by
  have derivative (value : ℝ) : HasDerivAt primitiveTen (-512 * value ^ 4 * (1 - value) ^ 4) value := by
    have base := hasDerivAt_id value
    convert! ((((((base.pow 5).div_const 5).sub (((base.pow 6).const_mul 4).div_const 6)).add
      (((base.pow 7).const_mul 6).div_const 7)).sub (((base.pow 8).const_mul 4).div_const 8)).add
      ((base.pow 9).div_const 9)).const_mul (-512) using 1 <;> simp only [id_eq] <;> ring
  rw [radial_integral 10 primitiveTen _ derivative]
  · norm_num [primitiveTen]
  · intro radius
    dsimp [coordinate]
    field_simp
    <;> ring

theorem integral_eight : (∫ point : Vec 8, (2 / (1 + ‖point‖ ^ 2)) ^ 8) = 32 * Real.pi ^ 4 / 105 := by
  rw [integral_fun_norm_addHaar (volume : Measure (Vec 8)) (fun radius => (2 / (1 + radius ^ 2)) ^ 8)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, radial_eight,
    Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp) (0 : Vec 8)]
  norm_num [Nat.factorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem integral_ten : (∫ point : Vec 10, (2 / (1 + ‖point‖ ^ 2)) ^ 10) = 64 * Real.pi ^ 5 / 945 := by
  rw [integral_fun_norm_addHaar (volume : Measure (Vec 10)) (fun radius => (2 / (1 + radius ^ 2)) ^ 10)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, radial_ten,
    Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 5) (by simp) (0 : Vec 10)]
  norm_num [Nat.factorial]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end Cartan.EvenSphereRadialCalibration
