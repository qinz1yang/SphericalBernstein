import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

open Set

namespace Cartan.FoldedOrbitHeightControl

open FoldedSquareTube

theorem endpoint_ratio_bound {curvature : ℝ}
    (plus : 0 < Real.cos (1 / 2 ^ 15 : ℝ) - curvature * Real.sin (1 / 2 ^ 15 : ℝ))
    (minus : 0 < Real.cos (-(1 / 2 ^ 15 : ℝ)) - curvature * Real.sin (-(1 / 2 ^ 15 : ℝ))) :
    |curvature| ≤ 65536 := by
  let outer : ℝ := 1 / 2 ^ 15
  change 0 < Real.cos outer - curvature * Real.sin outer at plus
  change 0 < Real.cos (-outer) - curvature * Real.sin (-outer) at minus
  rw [Real.cos_neg, Real.sin_neg] at minus
  have coeff : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have nonneg : 0 ≤ outer := by norm_num [outer]
  have sine : 1 / 65536 ≤ Real.sin outer := by
    have low := Real.mul_le_sin nonneg (by dsimp [outer]; linarith [Real.pi_gt_three])
    linarith [mul_le_mul_of_nonneg_right coeff nonneg, show outer = 1/32768 by norm_num [outer]]
  have bound : |curvature| * Real.sin outer ≤ 1 := by
    rcases le_total 0 curvature with pos | neg
    · rw [abs_of_nonneg pos]; linarith [Real.cos_le_one outer]
    · rw [abs_of_nonpos neg]; linarith [Real.cos_le_one outer]
  calc
    |curvature| = (|curvature| * (1 / 65536)) * 65536 := by ring
    _ ≤ (|curvature| * Real.sin outer) * 65536 := by gcongr
    _ ≤ 1 * 65536 := mul_le_mul_of_nonneg_right bound (by norm_num)
    _ = _ := one_mul _

theorem normal_gap_bound {points : Field (Vec 3)} {param logq label : ℝ} (index : Fin 3)
    (sheets : ∀ height : ℝ, |height| ≤ 1 / 2 ^ 15 → sheetBounds points param logq label height) :
    |sliceGap (sliceNormal points logq label) index| ≤ 65536 * sliceGap (points logq label) index := by
  have plus := sheets (1 / 2 ^ 15) (by norm_num)
  have minus := sheets (-(1 / 2 ^ 15)) (by norm_num)
  have positive : 0 < sliceGap (points logq label) index := plus.2.2.1 index
  have bound := endpoint_ratio_bound (plus.2.2.2.2.2 index.succ) (minus.2.2.2.2.2 index.succ)
  change |-sliceGap (sliceNormal points logq label) index / sliceGap (points logq label) index| ≤ _ at bound
  rw [abs_div, abs_neg, abs_of_pos positive, div_le_iff₀ positive] at bound
  exact bound

theorem smaller_height {height value normal : ℝ} (mem : height ∈ heights) (positive : 0 ≤ value)
    (bound : |normal| ≤ 65536 * value) :
    (1 / 2 : ℝ) * value ≤ Real.cos height * value + Real.sin height * normal := by
  have small : |height| ≤ 1 / 2 ^ 18 := abs_le.mpr mem
  have sine : |Real.sin height| ≤ 1 / 2 ^ 18 := Real.abs_sin_le_abs.trans small
  have cosine : 3 / 4 ≤ Real.cos height := by
    have sq := mul_self_le_mul_self (abs_nonneg height) small
    rw [← pow_two, sq_abs] at sq
    linarith only [Real.one_sub_sq_div_two_le_cos (x := height), sq]
  have term := mul_le_mul sine bound (abs_nonneg normal) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 18)
  rw [← abs_mul] at term
  linarith [neg_abs_le (Real.sin height * normal), mul_le_mul_of_nonneg_right cosine positive]

end Cartan.FoldedOrbitHeightControl
