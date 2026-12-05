import Mathlib

noncomputable section

namespace Cartan.FoldedSlabScaledDistance

variable {Source Target : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

private theorem dist_scale {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {point : Space} (unit : ‖point‖ = 1) (first second : ℝ) :
    dist (first • point) (second • point) = dist first second := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, unit, mul_one, dist_eq_norm]

theorem compare {first second : Source} {left right : Target} {scale radius bound : ℝ}
    (scalePos : 0 < scale) (radiusPos : 0 < radius) (factor : 0 ≤ bound)
    (secondUnit : ‖second‖ = 1) (leftUnit : ‖left‖ = 1) (rightUnit : ‖right‖ = 1)
    (control : dist first second ≤ bound * dist left right) :
    dist (radius • first) (scale • second) ≤ (2 * bound + 1) * dist (radius • left) (scale • right) ∧
      dist left right ≤ (2 / radius) * dist (radius • left) (scale • right) := by
  let chord := dist (radius • left) (scale • right)
  have radial : dist radius scale ≤ chord := by
    have normControl := dist_norm_norm_le (radius • left) (scale • right)
    simpa only [chord, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos scalePos, abs_of_pos radiusPos,
      leftUnit, rightUnit, mul_one] using normControl
  have angular := dist_triangle (radius • left) (scale • right) (radius • right)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos radiusPos, dist_scale rightUnit, dist_comm scale radius] at angular
  have unitControl : radius * dist left right ≤ 2 * chord := by linarith only [angular, radial]
  constructor
  · have triangle := dist_triangle (radius • first) (radius • second) (scale • second)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos radiusPos, dist_scale secondUnit] at triangle
    have scaled := mul_le_mul_of_nonneg_left control radiusPos.le
    have weighted := mul_le_mul_of_nonneg_left unitControl factor
    change _ ≤ (2 * bound + 1) * chord
    linarith only [triangle, scaled, weighted, radial]
  · rw [div_mul_eq_mul_div, le_div_iff₀ radiusPos, mul_comm (dist left right)]
    exact unitControl

end Cartan.FoldedSlabScaledDistance
