import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Cartan.GaugeLaplacianRowEstimate

theorem bounds {lap slope scaled trace linear curvature radius ceiling drift : ℝ}
    (slopeNonneg : 0 ≤ slope) (slopeBound : slope ≤ radius) (curvatureNonneg : 0 ≤ curvature)
    (ceilingNonneg : 0 ≤ ceiling) (coefficient : linear ^ 2 + 1 ≤ ceiling ^ 2)
    (rounding : ceiling + 2 * curvature * radius ≤ drift)
    (estimate : |lap| ≤ linear * scaled + trace + curvature * slope ^ 2) :
    let density := slope ^ 2 + scaled ^ 2 + trace ^ 2
    |lap| ≤ drift * Real.sqrt density ∧ 2 * |lap| * slope ≤ drift * density := by
  let density := slope ^ 2 + scaled ^ 2 + trace ^ 2
  let height := Real.sqrt (scaled ^ 2 + trace ^ 2)
  let root := Real.sqrt density
  have heightNonneg : 0 ≤ height := Real.sqrt_nonneg _
  have heightSq : height ^ 2 = scaled ^ 2 + trace ^ 2 := Real.sq_sqrt (by positivity)
  have densityNonneg : 0 ≤ density := by dsimp [density]; positivity
  have rootSq : root ^ 2 = density := Real.sq_sqrt densityNonneg
  have rootNonneg : 0 ≤ root := Real.sqrt_nonneg _
  have parts : density = slope ^ 2 + height ^ 2 := by dsimp [density]; linarith only [heightSq]
  have heightLe : height ≤ root := (sq_le_sq₀ heightNonneg rootNonneg).mp (by linarith only [rootSq, parts, sq_nonneg slope])
  have slopeLe : slope ≤ root := (sq_le_sq₀ slopeNonneg rootNonneg).mp (by linarith only [rootSq, parts, sq_nonneg height])
  have cauchy : linear * scaled + trace ≤ ceiling * height := by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg ceilingNonneg heightNonneg)).mp ?_)
    rw [sq_abs, mul_pow, heightSq]
    have scaledBound := mul_le_mul_of_nonneg_right coefficient (add_nonneg (sq_nonneg scaled) (sq_nonneg trace))
    nlinarith only [scaledBound, sq_nonneg (scaled - linear * trace)]
  have curvatureBound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right slopeBound slopeNonneg) curvatureNonneg
  have raw : |lap| ≤ ceiling * height + (curvature * radius) * slope := by
    linarith only [estimate, cauchy, curvatureBound]
  have lossNonneg := mul_nonneg curvatureNonneg (slopeNonneg.trans slopeBound)
  change |lap| ≤ drift * root ∧ 2 * |lap| * slope ≤ drift * density
  constructor
  · calc
      |lap| ≤ ceiling * root + (curvature * radius) * root := raw.trans
        (add_le_add (mul_le_mul_of_nonneg_left heightLe ceilingNonneg) (mul_le_mul_of_nonneg_left slopeLe lossNonneg))
      _ = (ceiling + curvature * radius) * root := (add_mul ..).symm
      _ ≤ drift * root := mul_le_mul_of_nonneg_right (by linarith only [rounding, lossNonneg]) rootNonneg
  · have cross : 2 * height * slope ≤ density := by nlinarith only [parts, sq_nonneg (height - slope)]
    have slopeSq : slope ^ 2 ≤ density := by linarith only [parts, sq_nonneg height]
    calc
      2 * |lap| * slope ≤ 2 * (ceiling * height + curvature * radius * slope) * slope :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left raw (by norm_num)) slopeNonneg
      _ = ceiling * (2 * height * slope) + (2 * (curvature * radius)) * slope ^ 2 := by ring
      _ ≤ ceiling * density + (2 * (curvature * radius)) * density :=
        add_le_add (mul_le_mul_of_nonneg_left cross ceilingNonneg)
          (mul_le_mul_of_nonneg_left slopeSq (mul_nonneg (by norm_num) lossNonneg))
      _ = (ceiling + 2 * curvature * radius) * density := by ring
      _ ≤ drift * density := mul_le_mul_of_nonneg_right rounding densityNonneg

end Cartan.GaugeLaplacianRowEstimate
