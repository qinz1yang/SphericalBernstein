import Mathlib

namespace Cartan.FoldedSharpMeridianTransfer

theorem dual_norm_bound {speed radial angular bound : ℝ} (nonneg : 0 ≤ bound)
    (test : ∀ clock slide : ℝ, |clock * radial + slide * angular| ≤
      bound * Real.sqrt ((1 + speed ^ 2) * clock ^ 2 + slide ^ 2)) :
    Real.sqrt (radial ^ 2 / (1 + speed ^ 2) + angular ^ 2) ≤ bound := by
  let weight := 1 + speed ^ 2
  let square := radial ^ 2 / weight + angular ^ 2
  have positive : 0 < weight := by dsimp [weight]; positivity
  have squareNonneg : 0 ≤ square := by dsimp [square]; positivity
  have pair : radial / weight * radial + angular * angular = square := by
    dsimp [square]; ring
  have metric : weight * (radial / weight) ^ 2 + angular ^ 2 = square := by
    dsimp [square]; field_simp [positive.ne']
  have tested := test (radial / weight) angular
  change |radial / weight * radial + angular * angular| ≤
    bound * Real.sqrt (weight * (radial / weight) ^ 2 + angular ^ 2) at tested
  rw [pair, abs_of_nonneg squareNonneg, metric] at tested
  change Real.sqrt square ≤ bound
  rcases (Real.sqrt_nonneg square).eq_or_lt with zero | pos
  · simpa only [← zero] using nonneg
  · apply le_of_mul_le_mul_right _ pos
    simpa only [← sq, Real.sq_sqrt squareNonneg] using tested

end Cartan.FoldedSharpMeridianTransfer
