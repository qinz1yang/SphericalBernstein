import Cartan.Lib.PhysicalDistanceBochnerForms
import Cartan.Lib.PhysicalParallelGateEstimates
import Cartan.Lib.ParallelFiberScalars

noncomputable section

namespace Cartan.PhysicalBochnerFiberRates

open PhysicalDistanceBochnerForms PhysicalDistanceMassForms ParallelFiber

theorem parallel_bounds {dim : ℕ} (row : dim = 4 ∨ dim = 6) {curv : Fin (dim + 4) → ℝ}
    (potential : fiberPotential curv ≤ if dim = 4 then 4393 else 1346)
    {angle : ℝ} (small : |angle| ≤ 1 / 320000) :
    (∀ index, 0 < parallelFactor curv angle index) ∧
    (∑ index, rate curv angle index ^ 2) ≤ shapeCap dim ^ 2 ∧
    |(∑ index, rate curv angle index) + fiberTrace curv| ≤
      (((dim + 4 : ℕ) : ℝ) + shapeCap dim ^ 2) * |angle| := by
  have coarse : fiberPotential curv ≤ 4393 := potential.trans (by split_ifs <;> norm_num)
  have lower (index) := (PhysicalParallelGateEstimates.factor_bounds coarse small index).1
  have positive (index) : 0 < parallelFactor curv angle index := lt_of_lt_of_le (by norm_num) (lower index)
  have shift (index) : |rate curv angle index + curv index| ≤
      (|angle| * (1000 / 999)) * (1 + curv index ^ 2) := by
    rw [rate_shift curv (positive index).ne', abs_mul, abs_neg, abs_div, abs_of_pos (positive index),
      abs_of_pos (by positivity : 0 < 1 + curv index ^ 2)]
    gcongr
    apply (div_le_iff₀ (positive index)).2
    calc
      |Real.sin angle| ≤ |angle| := Real.abs_sin_le_abs
      _ = |angle| * (1000 / 999) * (999 / 1000) := by ring
      _ ≤ _ := by gcongr; exact lower index
  have square (index) : 1 + rate curv angle index ^ 2 ≤ (101 / 100) * (1 + curv index ^ 2) := by
    rw [rate_identity curv (positive index).ne']
    gcongr
    change 1 / parallelFactor curv angle index ^ 2 ≤ 101 / 100
    apply (div_le_iff₀ (sq_pos_of_pos (positive index))).mpr
    have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 999 / 1000) (lower index) 2
    linarith only [low]
  have cap : (101 / 100) * fiberPotential curv ≤ ((dim + 4 : ℕ) : ℝ) + shapeCap dim ^ 2 := by
    rcases row with rfl | rfl <;> norm_num [shapeCap] at potential ⊢ <;> linarith only [potential]
  refine ⟨positive, ?_, ?_⟩
  · have total := Finset.sum_le_sum (s := Finset.univ) (fun index _ => square index)
    rw [← Finset.mul_sum, ← potential_eq, ← potential_eq] at total
    unfold fiberPotential at total cap
    linarith only [total, cap]
  · rw [fiberTrace, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ index, |rate curv angle index + curv index| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ index, (|angle| * (1000 / 999)) * (1 + curv index ^ 2) :=
        Finset.sum_le_sum (fun index _ => shift index)
      _ = |angle| * ((1000 / 999) * fiberPotential curv) := by rw [← Finset.mul_sum, ← potential_eq, mul_assoc]
      _ ≤ |angle| * (((dim + 4 : ℕ) : ℝ) + shapeCap dim ^ 2) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right (by norm_num : (1000 / 999 : ℝ) ≤ 101 / 100)
          (by rw [potential_eq]; exact Finset.sum_nonneg fun _ _ => by positivity)).trans cap
      _ = _ := mul_comm ..

end Cartan.PhysicalBochnerFiberRates
