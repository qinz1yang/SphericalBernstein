import Cartan.Spec.physical_chord_gate_row_arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Cartan.Proof

open Cartan.PhysicalChordGauge

private theorem exp_nat_bound (power : ℕ) :
    Real.exp (power : ℝ) ≤ (68 / 25 : ℝ) ^ power := by
  have expOne : Real.exp 1 ≤ (68 / 25 : ℝ) :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  simpa only [mul_one] using
    (Real.exp_nat_mul 1 power).le.trans (pow_le_pow_left₀ (Real.exp_pos _).le expOne power)

private theorem exp_eleven_halves_bound : Real.exp (11 / 2) ≤ 250 := by
  have square : Real.exp (11 / 2) ^ 2 = Real.exp 11 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have bound := (exp_nat_bound 11).trans (show (68 / 25 : ℝ) ^ 11 ≤ 250 ^ 2 by norm_num)
  change Real.exp 11 ≤ 250 ^ 2 at bound
  rw [← square] at bound
  nlinarith [sq_nonneg (Real.exp (11 / 2) - 250)]

private theorem peak_bound (half : ℕ) {scale : ℝ} (positive : 0 < scale) :
    peak half scale ≤ 1 / (12 * scale) ^ half := by
  unfold peak
  have base : 12 * scale ≤ 4 * Real.pi * scale := by
    gcongr
    linarith [Real.pi_gt_three]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) base half)

private theorem row_bound (half : ℕ) {loss gradientLoss curvature small trace mass area
    massMax areaMax firstExp secondExp : ℝ} (smallPos : 0 < small)
    (massBound : mass ≤ massMax) (areaBound : area ≤ areaMax)
    (massMaxNonneg : 0 ≤ massMax) (areaMaxNonneg : 0 ≤ areaMax)
    (firstBound : Real.exp ((curvature / 4 + loss) * small +
      2 * (gradientLoss * Real.sqrt half) * Real.sqrt small) ≤ firstExp)
    (secondBound : Real.exp (curvature / 4 * (1 / 5 - small)) ≤ secondExp) :
    envelope half loss gradientLoss curvature small (1 / 5) trace mass area ≤
      firstExp * (1 / (12 * small) ^ half * massMax +
        trace ^ 2 * (1 / (12 * (1 / 5 : ℝ)) ^ half * areaMax) * secondExp) := by
  have firstNonneg := (Real.exp_pos _).le.trans firstBound
  have secondNonneg := (Real.exp_pos _).le.trans secondBound
  have peakNonneg (scale : ℝ) (scalePos : 0 < scale) : 0 ≤ peak half scale := by
    unfold peak
    positivity
  have massTerm : peak half small * mass ≤ 1 / (12 * small) ^ half * massMax :=
    (mul_le_mul_of_nonneg_left massBound (peakNonneg small smallPos)).trans
      (mul_le_mul_of_nonneg_right (peak_bound half smallPos) massMaxNonneg)
  have areaTerm : peak half (1 / 5) * area ≤ 1 / (12 * (1 / 5 : ℝ)) ^ half * areaMax :=
    (mul_le_mul_of_nonneg_left areaBound (peakNonneg _ (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (peak_bound half (by norm_num)) areaMaxNonneg)
  have traceTerm : trace ^ 2 * (peak half (1 / 5) * area) *
      Real.exp (curvature / 4 * (1 / 5 - small)) ≤
      trace ^ 2 * (1 / (12 * (1 / 5 : ℝ)) ^ half * areaMax) * secondExp :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left areaTerm (sq_nonneg trace))
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left secondBound (by positivity))
  unfold envelope
  exact (mul_le_mul_of_nonneg_left (add_le_add massTerm traceTerm) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right firstBound (by positivity))

theorem physical_chord_gate_row_arithmetic : Cartan.Spec.physical_chord_gate_row_arithmetic := by
  intro dim mass area dimCases massBound areaBound
  rcases dimCases with rfl | rfl
  · norm_num [sampleTime, halfDim, reaction, drift, curvatureCap, traceCap, areaCap] at *
    have sqrtDim : Real.sqrt 4 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have sqrtTime : Real.sqrt (1 / 3400) ≤ 1 / 58 := Real.sqrt_le_iff.mpr (by norm_num)
    have firstBound : Real.exp ((65 / 4 + 11400) * (1 / 3400) +
        2 * (30 * Real.sqrt 4) * Real.sqrt (1 / 3400)) ≤ 250 := by
      apply le_trans (Real.exp_le_exp.mpr _) exp_eleven_halves_bound
      calc
        _ ≤ ((65 : ℝ) / 4 + 11400) * (1 / 3400) + 2 * (30 * 2) * (1 / 58) := by gcongr
        _ ≤ _ := by norm_num
    have secondBound : Real.exp (65 / 4 * (1 / 5 - 1 / 3400)) ≤ 55 := by
      calc
        _ ≤ Real.exp (4 : ℕ) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ (68 / 25 : ℝ) ^ 4 := exp_nat_bound 4
        _ ≤ _ := by norm_num
    exact (row_bound 4 (by norm_num) massBound areaBound (by norm_num) (by norm_num)
      (by convert firstBound using 1 <;> norm_num)
      (by convert secondBound using 1 <;> norm_num)).trans (by norm_num)
  · norm_num [sampleTime, halfDim, reaction, drift, curvatureCap, traceCap, areaCap] at *
    have sqrtDim : Real.sqrt 5 ≤ 7 / 3 := Real.sqrt_le_iff.mpr (by norm_num)
    have sqrtTime : Real.sqrt (1 / 700) ≤ 1 / 26 := Real.sqrt_le_iff.mpr (by norm_num)
    have expSix : Real.exp (6 : ℕ) ≤ 405 :=
      (exp_nat_bound 6).trans (by norm_num)
    have firstBound : Real.exp ((101 / 4 + 3042) * (1 / 700) +
        2 * (9 * Real.sqrt 5) * Real.sqrt (1 / 700)) ≤ 405 := by
      apply le_trans (Real.exp_le_exp.mpr _) expSix
      calc
        _ ≤ ((101 : ℝ) / 4 + 3042) * (1 / 700) + 2 * (9 * (7 / 3)) * (1 / 26) := by gcongr
        _ ≤ _ := by norm_num
    have secondBound : Real.exp (101 / 4 * (1 / 5 - 1 / 700)) ≤ 405 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans expSix
    exact (row_bound 5 (by norm_num) massBound areaBound (by norm_num) (by norm_num)
      (by convert firstBound using 1 <;> norm_num)
      (by convert secondBound using 1 <;> norm_num)).trans (by norm_num)

end Cartan.Proof
