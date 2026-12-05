import Cartan.Lib.ParallelFiberScalars

noncomputable section

open scoped BigOperators

namespace Cartan.ParallelFiber

open PhysicalDistanceMassForms

variable {size : ℕ} {curv : Fin size → ℝ}

theorem factor_deviation (potential : fiberPotential curv ≤ 4393) {height scale : ℝ}
    (height_le : |height| ≤ scale / 320000) (idx : Fin size) :
    |parallelFactor curv height idx - 1| ≤ scale / 4500 := by
  have term := Finset.single_le_sum (f := fun idx => curv idx ^ 2)
    (fun idx _ => sq_nonneg _) (Finset.mem_univ idx)
  have hk : |curv idx| ≤ 67 := by
    unfold fiberPotential at potential
    nlinarith [sq_abs (curv idx), Nat.cast_nonneg (α := ℝ) size]
  have hcos : |Real.cos height - 1| ≤ |height| := by
    simpa using Real.abs_cos_sub_cos_le height 0
  have hsin : |Real.sin height| ≤ |height| := Real.abs_sin_le_abs
  calc
    _ = |(Real.cos height - 1) - curv idx * Real.sin height| := by unfold parallelFactor; ring_nf
    _ ≤ |Real.cos height - 1| + |curv idx * Real.sin height| := abs_sub _ _
    _ ≤ |height| + 67 * |height| := by rw [abs_mul]; gcongr
    _ ≤ _ := by linarith [abs_nonneg height]

theorem weight_deviation {factor radius : ℝ} (hr : radius ≤ 1 / 1000)
    (hf : |factor - 1| ≤ radius) : |1 / factor ^ 2 - 1| ≤ (21 / 10 : ℝ) * radius := by
  have hh := abs_le.mp hf
  have hp : 0 < factor := by linarith
  have hlo : (999 / 1000 : ℝ) ^ 2 ≤ factor ^ 2 := by gcongr <;> linarith
  have hid : 1 / factor ^ 2 - 1 = -((factor - 1) * (factor + 1)) / factor ^ 2 := by
    field_simp; ring
  rw [hid, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg factor),
    abs_of_pos (show 0 < factor + 1 by linarith), div_le_iff₀ (sq_pos_of_pos hp)]
  calc
    _ ≤ radius * (2001 / 1000) := by gcongr <;> linarith
    _ ≤ 21 / 10 * radius * factor ^ 2 := by
      have hrad : 0 ≤ radius := (abs_nonneg _).trans hf
      nlinarith only [mul_le_mul_of_nonneg_left hlo hrad, hrad]

theorem jac_deviation (dim_le : size ≤ 10) {height scale : ℝ} (hs : scale ∈ Set.Icc 0 1)
    (factors : ∀ idx, |parallelFactor curv height idx - 1| ≤ scale / 4500) :
    |jac curv height - 1| ≤ 5 * (scale / 1995) := by
  let rad := scale / 4500
  have hr : 0 ≤ rad := by dsimp [rad]; linarith [hs.1]
  have hsmall : rad ≤ 1 / 1000 := by dsimp [rad]; linarith [hs.2]
  have hdim : (size : ℝ) ≤ 10 := by exact_mod_cast dim_le
  have bounds (idx) : -rad ≤ parallelFactor curv height idx - 1 ∧
      parallelFactor curv height idx - 1 ≤ rad := abs_le.mp (factors idx)
  have hlo : (1 - rad) ^ size ≤ jac curv height := by
    simpa [jac] using (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin size => 1 - rad) (g := parallelFactor curv height)
      (fun _ _ => by linarith) (fun idx _ => by linarith [(bounds idx).1]))
  have hhi : jac curv height ≤ (1 + rad) ^ size := by
    simpa [jac] using (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := parallelFactor curv height) (g := fun _ => 1 + rad)
      (fun idx _ => by linarith [(bounds idx).1]) (fun idx _ => by linarith [(bounds idx).2]))
  have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ -rad by linarith) size
  rw [← sub_eq_add_neg] at hber
  have hpow := abs_pow_sub_pow_le (a := 1 + rad) (b := (1 : ℝ)) (n := size)
  simp only [one_pow, add_sub_cancel_left, abs_of_nonneg hr, abs_one,
    abs_of_nonneg (show 0 ≤ 1 + rad by linarith), max_eq_left (show 1 ≤ 1 + rad by linarith)] at hpow
  have hpower : (1 + rad) ^ (size - 1) ≤ (1001 / 1000 : ℝ) ^ 10 := by
    calc
      _ ≤ (1001 / 1000 : ℝ) ^ (size - 1) := by gcongr <;> linarith
      _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); omega
  have htop : (1 + rad) ^ size - 1 ≤ 11 * rad := by
    calc
      _ ≤ _ := (le_abs_self _).trans hpow
      _ ≤ rad * 10 * (1001 / 1000 : ℝ) ^ 10 := by gcongr
      _ ≤ _ := by linarith
  have hbot : (size : ℝ) * rad ≤ 10 * rad := by gcongr
  apply abs_le.mpr
  constructor <;> dsimp [rad] at * <;> linarith [hs.1]

theorem slope_comparison {point : Jet size}
    (factors : ∀ idx, |parallelFactor curv point.1 idx - 1| ≤ 1 / 1000) :
    ‖point.2‖ ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 * parallelSlopeSquare curv point ∧
    parallelSlopeSquare curv point ≤ (1000 / 999 : ℝ) ^ 2 * ‖point.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, parallelSlopeSquare, Finset.mul_sum, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro idx _
  all_goals
    have hh := abs_le.mp (factors idx)
    have hc : 0 < parallelFactor curv point.1 idx := by linarith
    rw [div_pow (point.2.ofLp idx)]
  · rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hc), mul_comm ((1001 / 1000 : ℝ) ^ 2)]
    gcongr <;> linarith
  · rw [div_le_iff₀ (sq_pos_of_pos hc)]
    have hlow : (999 / 1000 : ℝ) ^ 2 ≤ parallelFactor curv point.1 idx ^ 2 := by gcongr <;> linarith
    nlinarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg (point.2 idx))]

theorem gate_controls (dim_le : size ≤ 10) (potential : fiberPotential curv ≤ 4393)
    {point : Jet size} (height_le : |point.1| ≤ 1 / 320000)
    (gate : gaugeSquare curv point ≤ (1 / 2000 : ℝ) ^ 2) :
    ‖point.2‖ ≤ 1 / 1995 ∧ areaRatio curv point * gaugeSquare curv point ≤
      (33 / 32) * ((1000 / 999 : ℝ) ^ 2 * ‖point.2‖ ^ 2 + 160 ^ 2 * point.1 ^ 2) := by
  have factors := factor_deviation potential height_le
  have hr : 0 ≤ parallelSlopeSquare curv point := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hden : 0 < 1 + parallelSlopeSquare curv point := by linarith
  have hp : parallelSlopeSquare curv point / (1 + parallelSlopeSquare curv point) ≤ (1 / 2000 : ℝ)^2 := by
    unfold gaugeSquare at gate; linarith [sq_nonneg (160 * point.1)]
  have hbound := (div_le_iff₀ hden).mp hp
  have cmp := slope_comparison (fun idx => (factors idx).trans (by norm_num) :
    ∀ idx, |parallelFactor curv point.1 idx - 1| ≤ 1 / 1000)
  have hj := abs_le.mp (jac_deviation dim_le (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) factors)
  have hs : Real.sqrt (1 + parallelSlopeSquare curv point) ≤ 1001 / 1000 := by
    apply (Real.sqrt_le_left (by norm_num)).2; linarith
  have ha : areaRatio curv point ≤ 33 / 32 := by
    change jac _ _ * Real.sqrt _ ≤ _
    calc
      _ ≤ (1 + 5 * (1 / 1995 : ℝ)) * (1001 / 1000) := by gcongr <;> linarith
      _ ≤ _ := by norm_num
  have hquot : parallelSlopeSquare curv point / (1 + parallelSlopeSquare curv point) ≤ parallelSlopeSquare curv point := by
    apply div_le_self hr; linarith
  have hg0 : 0 ≤ gaugeSquare curv point := by unfold gaugeSquare; positivity
  constructor
  · nlinarith only [hbound, cmp.1, sq_nonneg (‖point.2‖ - 1 / 1995)]
  · apply mul_le_mul ha _ hg0 (by norm_num)
    unfold gaugeSquare
    linarith [cmp.2]

end Cartan.ParallelFiber
