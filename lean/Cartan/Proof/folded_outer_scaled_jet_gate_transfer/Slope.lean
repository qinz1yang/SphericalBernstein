import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

namespace Cartan.OuterScaledJetTransfer

open Folded SharpContinuation FoldedContactJetIntegration

private theorem two_norm_le (vector : Vec 2) : ‖vector‖ ≤ |vector 0| + |vector 1| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [sq_abs (vector 0), sq_abs (vector 1),
    mul_nonneg (abs_nonneg (vector 0)) (abs_nonneg (vector 1))]

theorem slope_le {sectionMap : Field (Vec 4)} {param time label bound tolerance : ℝ}
    {angle height : Field ℝ} (boundPos : 0 < bound) (tolPos : 0 < tolerance)
    (clockLe : timeRate param time * Real.exp time ≤ bound)
    (driftLe : |(measureSlice (sectionSlice sectionMap) param time label).drift| ≤ bound)
    (invLe : |(measureSlice (sectionSlice sectionMap) param time label).length⁻¹| ≤ bound)
    (radialClose : |derivAxis 0 angle time label - derivAxis 0 height time label| ≤ Real.exp time * tolerance)
    (angularClose : |derivAxis 1 angle time label - derivAxis 1 height time label| ≤ tolerance) :
    √(slopeSq param sectionMap angle time label) ≤
      √(slopeSq param sectionMap height time label) + 3 * bound * tolerance := by
  let slice := measureSlice (sectionSlice sectionMap) param time label
  let rate := timeRate param time
  let root := √(1 + slice.speed ^ 2)
  let radial := derivAxis 0 angle time label - derivAxis 0 height time label
  let angular := derivAxis 1 angle time label - derivAxis 1 height time label
  let newSlope := slope (sectionSlice sectionMap) param angle (time, label)
  let oldSlope := slope (sectionSlice sectionMap) param height (time, label)
  have rateNonneg : 0 ≤ rate := Real.sqrt_nonneg _
  have rootLe : 1 ≤ root := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have rootPos : 0 < root := zero_lt_one.trans_le rootLe
  have rowZero : (newSlope - oldSlope) 0 = angular * slice.length⁻¹ := by
    change _ / slice.length - _ / slice.length = (_ - _) * slice.length⁻¹
    ring
  have rowOne : (newSlope - oldSlope) 1 = (rate * radial - slice.drift * angular) / root := by
    change (rate * _ - slice.drift * _) / root - (rate * _ - slice.drift * _) / root =
      (rate * (_ - _) - slice.drift * (_ - _)) / root
    ring
  have angleLe : |(newSlope - oldSlope) 0| ≤ bound * tolerance := by
    rw [rowZero, abs_mul, mul_comm bound]
    exact mul_le_mul angularClose invLe (abs_nonneg _) tolPos.le
  have radialLe : |rate * radial| ≤ bound * tolerance := calc
    _ = rate * |radial| := by rw [abs_mul, abs_of_nonneg rateNonneg]
    _ ≤ rate * (Real.exp time * tolerance) := mul_le_mul_of_nonneg_left radialClose rateNonneg
    _ = (rate * Real.exp time) * tolerance := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right clockLe tolPos.le
  have driftTerm : |slice.drift * angular| ≤ bound * tolerance := by
    rw [abs_mul]
    exact mul_le_mul driftLe angularClose (abs_nonneg _) boundPos.le
  have timeLe : |(newSlope - oldSlope) 1| ≤ 2 * (bound * tolerance) := by
    rw [rowOne, abs_div, abs_of_pos rootPos]
    apply (div_le_self (abs_nonneg _) rootLe).trans
    linarith only [abs_sub (rate * radial) (slice.drift * angular), radialLe, driftTerm]
  have diffLe : ‖newSlope - oldSlope‖ ≤ 3 * bound * tolerance :=
    (two_norm_le _).trans (by linarith only [angleLe, timeLe])
  have newId : ‖newSlope‖ ^ 2 = slopeSq param sectionMap angle time label :=
    norm_slope sectionMap param angle (time, label)
  have oldId : ‖oldSlope‖ ^ 2 = slopeSq param sectionMap height time label :=
    norm_slope sectionMap param height (time, label)
  rw [← newId, ← oldId, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖newSlope‖ = ‖newSlope - oldSlope + oldSlope‖ := by rw [sub_add_cancel]
    _ ≤ ‖newSlope - oldSlope‖ + ‖oldSlope‖ := norm_add_le ..
    _ ≤ _ := by linarith only [diffLe]

end Cartan.OuterScaledJetTransfer
