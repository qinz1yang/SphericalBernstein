import Cartan.Lib.ReflectedAxialLift

noncomputable section

namespace Cartan.AxialLinkJacobian

open Cartan.Axial

theorem physical_scale_bounds {dim : ℕ} (dim_ge : 4 ≤ dim) :
    0 < parameter dim ∧ parameter dim ≤ 1 := by
  have dim_real : (4 : ℝ) ≤ dim := by exact_mod_cast dim_ge
  have denom : 0 < (dim : ℝ) - 1 := by linarith
  exact ⟨div_pos (by norm_num) denom, (div_le_iff₀ denom).2 (by linarith)⟩

theorem length_data {scale : ℝ} (pos : 0 < scale) (small : scale ≤ 1) (height : ℝ) :
    0 < dilationLength scale height ∧
    dilationLength scale height ^ 2 = 1 + (scale⁻¹ - 1) * height ^ 2 := by
  have coeff : 0 ≤ scale⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ pos).2 small)
  have rad : 0 < 1 + (scale⁻¹ - 1) * height ^ 2 := by positivity
  exact ⟨Real.sqrt_pos.2 rad, Real.sq_sqrt rad.le⟩

theorem weight_from_fiber_power {dim : ℕ} (dim_ge : 4 ≤ dim) {height : ℝ}
    (height_pos : 0 < height) (component : ℝ) :
    let scale := parameter dim
    let len := dilationLength scale height
    (height / (Real.sqrt scale * len)) ^ (dim - 1) *
        (normalLength scale component / (Real.sqrt scale * len ^ 6)) =
      scale ^ (5 / 2 : ℝ) * compactWeight scale height component := by
  let scale := parameter dim
  let len := dilationLength scale height
  let radius := height / (Real.sqrt scale * len)
  obtain ⟨pos, small⟩ := physical_scale_bounds dim_ge
  obtain ⟨len_pos, len_sq⟩ := length_data pos small height
  change 0 < scale at pos
  change 0 < len at len_pos
  change len ^ 2 = 1 + (scale⁻¹ - 1) * height ^ 2 at len_sq
  have root_pos := Real.sqrt_pos.2 pos
  have root_sq := Real.sq_sqrt pos.le
  have radius_pos : 0 < radius := div_pos height_pos (mul_pos root_pos len_pos)
  have weight_base : 1 + scale * (height⁻¹ ^ 2 - 1) = radius ^ (-2 : ℝ) := by
    rw [Real.rpow_neg radius_pos.le, Real.rpow_two]
    dsimp only [radius]
    rw [div_pow, mul_pow, root_sq, len_sq]
    field_simp
    ring
  have dim_real : (4 : ℝ) ≤ dim := by exact_mod_cast dim_ge
  have exponent : (-2 : ℝ) * (-3 - 3 / (2 * scale)) = ((dim - 1 + 6 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ dim)]
    dsimp [scale, parameter]
    field_simp [show (dim : ℝ) - 1 ≠ 0 by linarith]
    ring
  have scale_power : scale ^ (5 / 2 : ℝ) = Real.sqrt scale ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast pos.le]
    norm_num
  change radius ^ (dim - 1) * (normalLength scale component / (Real.sqrt scale * len ^ 6)) =
    scale ^ (5 / 2 : ℝ) * compactWeight scale height component
  rw [compactWeight, ite_eq_right pos.ne', weight_base, ← Real.rpow_mul radius_pos.le, exponent,
    Real.rpow_natCast, pow_add, scale_power]
  dsimp only [radius]
  field_simp

end Cartan.AxialLinkJacobian
