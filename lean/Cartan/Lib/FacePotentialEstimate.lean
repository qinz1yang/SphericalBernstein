import Cartan.Lib.FaceBoxAverages

noncomputable section

namespace Cartan.FacePotentialEstimate

open FaceBoxAverages

variable {dim : ℕ} (cell : Cell (.physical dim))

theorem expect_square_nonneg (field : bounded) : 0 ≤ expect cell (field ^ 2) := by
  simpa only [map_zero] using expect_le cell 0 (field ^ 2) (fun point _ => sq_nonneg (field.val point))

theorem expect_cauchy (first second : bounded) :
    (expect cell (first * second)) ^ 2 ≤ expect cell (first ^ 2) * expect cell (second ^ 2) := by
  have nonnegative (scalar : ℝ) : 0 ≤ expect cell (second ^ 2) * (scalar * scalar) +
      2 * expect cell (first * second) * scalar + expect cell (first ^ 2) := by
    have expand : (first + scalar • second)^2 = (scalar * scalar) • (second^2) +
        (2 * scalar) • (first * second) + first^2 := by
      apply Subtype.ext
      funext point
      change (first.val point + scalar * second.val point)^2 = _
      change _ = scalar * scalar * (second.val point)^2 + (2*scalar) * (first.val point * second.val point) + (first.val point)^2
      ring
    have h := expect_square_nonneg cell (first + scalar • second)
    rw [expand] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    linarith
  have discr := discrim_le_zero nonnegative
  unfold discrim at discr
  nlinarith only [discr]

theorem centered_potential (potential height : bounded) (upper oscillation tau : ℝ)
    (majorant : ∀ point ∈ box, potential.val point ≤ upper)
    (osc_bound : expect cell ((potential - constant (expect cell potential))^2) ≤ oscillation^2)
    (tau_nonneg : 0 ≤ tau) (exactAtZero : tau = 0 → oscillation = 0) :
    let mean := expect cell height
    let variance := expect cell ((height - constant mean)^2)
    expect cell (potential * height^2) ≤ (max 0 upper + oscillation^2 / tau) * variance +
      (expect cell potential + tau) * mean^2 := by
  let mean := expect cell height
  let potMean := expect cell potential
  let residual := height - constant mean
  let centered := potential - constant potMean
  let variance := expect cell (residual^2)
  let cross := expect cell (centered * residual)
  have zero_mean : expect cell residual = 0 := by simp [residual, expect_constant, mean]
  have var_nonneg : 0 ≤ variance := expect_square_nonneg cell residual
  have cs : cross^2 ≤ oscillation^2 * variance :=
    (expect_cauchy cell centered residual).trans (mul_le_mul_of_nonneg_right osc_bound var_nonneg)
  have young : 2 * mean * cross ≤ tau * mean^2 + oscillation^2 / tau * variance := by
    obtain zero | pos := tau_nonneg.eq_or_lt
    · have ho := exactAtZero zero.symm
      rw [ho] at cs
      have cross_zero : cross = 0 := by nlinarith [sq_nonneg cross]
      simp [cross_zero, zero.symm]
    · apply (le_of_mul_le_mul_right (a := tau) _ pos)
      calc
        _ ≤ tau^2 * mean^2 + oscillation^2 * variance := by nlinarith only [sq_nonneg (tau*mean-cross), cs]
        _ = _ := by field_simp [pos.ne']
  have compare := expect_le cell (potential * residual^2) ((max 0 upper) • (residual^2))
    (fun point inside => mul_le_mul_of_nonneg_right ((majorant point inside).trans (le_max_right 0 upper))
      (sq_nonneg (residual.val point)))
  rw [map_smul, smul_eq_mul] at compare
  have expand : potential * height^2 = potential * residual^2 + (2 * mean) • (centered * residual) +
      (2 * mean * potMean) • residual + mean^2 • potential := by
    apply Subtype.ext
    funext point
    change potential.val point * height.val point ^ 2 = potential.val point * (height.val point - mean)^2 +
      2 * mean * ((potential.val point - potMean) * (height.val point - mean)) +
      2 * mean * potMean * (height.val point - mean) + mean^2 * potential.val point
    ring
  change expect cell (potential * height^2) ≤ (max 0 upper + oscillation^2 / tau) * variance + (potMean + tau) * mean^2
  rw [expand]
  simp only [map_add, map_smul, smul_eq_mul, zero_mean, mul_zero, add_zero]
  change expect cell (potential * residual^2) + 2 * mean * cross + mean^2 * potMean ≤ _
  change expect cell (potential * residual^2) ≤ max 0 upper * variance at compare
  linarith

end Cartan.FacePotentialEstimate
