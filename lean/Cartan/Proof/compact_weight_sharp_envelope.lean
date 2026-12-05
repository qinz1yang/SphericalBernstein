import Cartan.Spec.compact_weight_sharp_envelope

namespace Cartan.Proof

private theorem compact_coefficient_lt_eight :
    (3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) < 8 := by
  have squared : ((3 : ℝ) ^ (9 / 2 : ℝ)) ^ 2 = 19683 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have power_lt : (3 : ℝ) ^ (9 / 2 : ℝ) < 144 := by
    by_contra! lower
    nlinarith only [squared, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 144) lower]
  have series := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at series
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 3)]
  linarith only [power_lt, series]

private theorem compact_radial_bound (scale radial : ℝ) (scale_nonneg : 0 ≤ scale)
    (scale_le : scale ≤ 1) (radial_nonneg : 0 ≤ radial) :
    (1 + radial) ^ (9 / 2 : ℝ) * (if scale = 0 then Real.exp (-3 * radial / 2)
      else (1 + scale * radial) ^ (-3 - 3 / (2 * scale))) ≤
      (3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) := by
  have numerator_pos : 0 < 1 + radial := by positivity
  have three_pos : 0 < (3 : ℝ) := by norm_num
  rw [Real.rpow_def_of_pos numerator_pos, Real.rpow_def_of_pos three_pos]
  split_ifs with scale_zero
  · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have tangent := Real.log_le_sub_one_of_pos (div_pos numerator_pos three_pos)
    rw [Real.log_div numerator_pos.ne' three_pos.ne'] at tangent
    linarith only [tangent]
  · let base := 1 + scale * radial
    have base_pos : 0 < base := by dsimp [base]; positivity
    have scale_pos : 0 < scale := lt_of_le_of_ne scale_nonneg (Ne.symm scale_zero)
    change Real.exp _ * base ^ _ ≤ _
    rw [Real.rpow_def_of_pos base_pos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have ratio_pos := div_pos numerator_pos three_pos
    have tangent := Real.log_le_sub_one_of_pos (div_pos ratio_pos base_pos)
    rw [Real.log_div ratio_pos.ne' base_pos.ne', Real.log_div numerator_pos.ne' three_pos.ne'] at tangent
    have reciprocal : -Real.log base ≤ base⁻¹ - 1 := by
      linarith only [Real.one_sub_inv_le_log_of_pos base_pos]
    have weighted : 3 * scale * (Real.log (1 + radial) - Real.log 3) -
        (1 + 2 * scale) * Real.log base ≤ -2 * scale := calc
      _ = 3 * scale * (Real.log (1 + radial) - Real.log 3 - Real.log base) +
          (1 - scale) * (-Real.log base) := by ring
      _ ≤ 3 * scale * ((1 + radial) / 3 / base - 1) +
          (1 - scale) * (base⁻¹ - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left tangent (by positivity))
          (mul_le_mul_of_nonneg_left reciprocal (sub_nonneg.mpr scale_le))
      _ = -2 * scale := by field_simp [base_pos.ne'] <;> dsimp [base] <;> ring
    apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * scale by positivity)).mp
    calc
      _ = 9 * scale * Real.log (1 + radial) - (6 * scale + 3) * Real.log base := by
        field_simp [scale_zero] <;> ring
      _ ≤ _ := by nlinarith only [weighted]

theorem compact_weight_sharp_envelope : Cartan.Spec.compact_weight_sharp_envelope := by
  refine ⟨compact_coefficient_lt_eight, ?_⟩
  intro scale scale_mem height component height_mem _
  rcases eq_or_lt_of_le height_mem.1 with height_zero | height_pos
  · subst height
    simp [Cartan.Axial.compactWeight]
  · let radial := height⁻¹ ^ 2 - 1
    have inverse_ge : 1 ≤ height⁻¹ := (one_le_inv₀ height_pos).2 height_mem.2
    have radial_nonneg : 0 ≤ radial := by
      dsimp [radial]
      nlinarith only [inverse_ge, sq_nonneg (height⁻¹ - 1)]
    have radial_eq : 1 + radial = height⁻¹ ^ 2 := by dsimp [radial]; ring
    have power_eq : (1 + radial) ^ (9 / 2 : ℝ) = height⁻¹ ^ 9 := by
      rw [radial_eq, ← Real.rpow_natCast_mul (inv_nonneg.mpr height_pos.le)]
      norm_num
    let decay : ℝ := if scale = 0 then Real.exp (-3 * radial / 2)
      else (1 + scale * radial) ^ (-3 - 3 / (2 * scale))
    have bound := compact_radial_bound scale radial scale_mem.1 scale_mem.2 radial_nonneg
    rw [power_eq] at bound
    change height⁻¹ ^ 9 * decay ≤ _ at bound
    have length_nonneg : 0 ≤ Cartan.Axial.normalLength scale component := Real.sqrt_nonneg _
    calc
      Cartan.Axial.compactWeight scale height component =
          (height⁻¹ ^ 9 * decay) * (Cartan.Axial.normalLength scale component * height ^ 3) := by
        change Cartan.Axial.normalLength scale component * height⁻¹ ^ 6 * decay = _
        field_simp [height_pos.ne'] <;> ring
      _ ≤ ((3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3)) *
          (Cartan.Axial.normalLength scale component * height ^ 3) :=
        mul_le_mul_of_nonneg_right bound (mul_nonneg length_nonneg (pow_nonneg height_pos.le 3))
      _ = _ := (mul_assoc _ _ _).symm

end Cartan.Proof
