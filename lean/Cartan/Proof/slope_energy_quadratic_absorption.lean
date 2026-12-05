import Cartan.Defs
import Cartan.Spec.slope_energy_quadratic_absorption
import Mathlib.Analysis.Real.Sqrt

namespace Cartan.Proof

/-- If `P ≥ 0` satisfies `P ^ 2 ≤ u * P + v` with `u, v ≥ 0`, then `P ≤ u + √v`. -/
theorem slope_energy_quadratic_absorption_root_bound (P u v : ℝ) (hP : 0 ≤ P)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : P ^ 2 ≤ u * P + v) : P ≤ u + Real.sqrt v := by
  by_contra hcon
  push_neg at hcon
  have hs := Real.sqrt_nonneg v
  have hsq := Real.sq_sqrt hv
  have h1 : 0 < P - u - Real.sqrt v := by linarith
  have h2 : 0 < P - u + Real.sqrt v := by linarith
  have h3 : 0 ≤ P - u := by linarith
  nlinarith [mul_pos h1 h2, mul_nonneg hu h3]

theorem slope_energy_quadratic_absorption :
    Cartan.Spec.slope_energy_quadratic_absorption := by
  intro x P a h A K E D b c l hP ha hA hK hE hD hb hc hl hx hpoly
  have hA2 : 0 < A ^ 2 := by positivity
  have habs : 0 ≤ |a| := abs_nonneg a
  have hh : 0 ≤ h := le_trans habs ha
  have ha2 : a ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ habs ha 2
  -- the absorbed quadratic inequality
  have h1 : A ^ 2 / 2 * P ^ 2 ≤
      ((E + 8 * K * A ^ 2) * h + c) * P + A ^ 2 * (D * h ^ 2 + b * h) := by
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
    have hcoef : 0 ≤ E + 8 * K * A ^ 2 := by positivity
    have e1 : ((E + 8 * K * A ^ 2) * |a| + c) * P ≤ ((E + 8 * K * A ^ 2) * h + c) * P := by
      apply mul_le_mul_of_nonneg_right _ hP
      nlinarith [mul_le_mul_of_nonneg_left ha hcoef]
    have e2 : A ^ 2 * (D * a ^ 2 + b * |a|) ≤ A ^ 2 * (D * h ^ 2 + b * h) := by
      apply mul_le_mul_of_nonneg_left _ hA2.le
      nlinarith [mul_le_mul_of_nonneg_left ha2 hD, mul_le_mul_of_nonneg_left ha hb]
    have e3 : A ^ 2 / 2 * P ^ 2 ≤ (A ^ 2 - l) * P ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hP2
      linarith
    linarith
  have hu0 : 0 ≤ (2 * E / A ^ 2 + 16 * K) * h + 2 * c / A ^ 2 := by positivity
  have hv0 : 0 ≤ 2 * D * h ^ 2 + 2 * b * h := by positivity
  have hquad : P ^ 2 ≤ ((2 * E / A ^ 2 + 16 * K) * h + 2 * c / A ^ 2) * P
      + (2 * D * h ^ 2 + 2 * b * h) := by
    have hA2ne : A ^ 2 ≠ 0 := hA2.ne'
    calc P ^ 2 = (2 / A ^ 2) * (A ^ 2 / 2 * P ^ 2) := by
          field_simp
      _ ≤ (2 / A ^ 2) * (((E + 8 * K * A ^ 2) * h + c) * P + A ^ 2 * (D * h ^ 2 + b * h)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 * E / A ^ 2 + 16 * K) * h + 2 * c / A ^ 2) * P
            + (2 * D * h ^ 2 + 2 * b * h) := by
          field_simp
          ring
  have hPle := slope_energy_quadratic_absorption_root_bound P _ _ hP hu0 hv0 hquad
  -- transfer to the candidate slope
  have hAh : 0 ≤ A * h := mul_nonneg hA.le hh
  have hx' : x ≤ P + A * h := by
    by_contra hcon
    push_neg at hcon
    have hAa : A ^ 2 * a ^ 2 ≤ A ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left ha2 hA2.le
    nlinarith [mul_nonneg hP hAh]
  have heq : (A + 16 * K + 2 * E / A ^ 2) * h + 2 * c / A ^ 2
      + Real.sqrt (2 * D * h ^ 2 + 2 * b * h)
      = A * h + (((2 * E / A ^ 2 + 16 * K) * h + 2 * c / A ^ 2)
      + Real.sqrt (2 * D * h ^ 2 + 2 * b * h)) := by ring
  rw [heq]
  linarith

end Cartan.Proof
