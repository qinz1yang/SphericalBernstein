import Mathlib

noncomputable section

open Filter Asymptotics
open scoped Topology InnerProductSpace

namespace Cartan.SymmetricWeightedNormVariation

variable {Target : Type*} [NormedAddCommGroup Target] [InnerProductSpace ℝ Target]

private theorem reflected {value : ℝ → Target} {velocity : Target} (der : HasDerivAt value velocity 0) :
    HasDerivAt (fun step : ℝ => value (-step)) (-velocity) 0 := by
  simpa [Function.comp_def] using (show HasDerivAt value velocity (-(0 : ℝ)) by simpa using der).scomp (0 : ℝ) (hasDerivAt_id' 0).neg

theorem norm_difference_at_zero {value : ℝ → Target} {velocity : Target}
    (der : HasDerivAt value velocity 0) (vanishes : value 0 = 0) :
    HasDerivAt (fun step => ‖value step‖ - ‖value (-step)‖) 0 0 := by
  have cancels := hasDerivAt_iff_isLittleO.mp (der.add (reflected der))
  simp only [Pi.add_apply, neg_zero, vanishes, add_zero, add_neg_cancel, sub_zero, smul_zero] at cancels
  rw [hasDerivAt_iff_isLittleO]
  simp only [vanishes, neg_zero, norm_zero, sub_zero, smul_zero]
  apply (isBigO_of_le (g := fun step => value step + value (-step)) (𝓝 0) ?_).trans_isLittleO cancels
  intro step
  simpa [Real.norm_eq_abs, sub_neg_eq_add] using abs_norm_sub_norm_le (value step) (-value (-step))

def rate (value velocity : Target) (weight weightRate : ℝ) : ℝ :=
  weightRate * ‖value‖ + weight * (inner ℝ value velocity / ‖value‖)

theorem centered_hasDerivAt {value : ℝ → Target} {weight : ℝ → ℝ} {velocity : Target} {weightRate : ℝ}
    (der : HasDerivAt value velocity 0) (wd : HasDerivAt weight weightRate 0) :
    HasDerivAt (fun step => (‖value step‖ * weight step - ‖value (-step)‖ * weight (-step)) / 2)
      (rate (value 0) velocity (weight 0) weightRate) 0 := by
  by_cases vanishes : value 0 = 0
  · let plus := fun step => (weight step + 1) ^ 2 • value step
    let minus := fun step => (weight step - 1) ^ 2 • value step
    have pos := norm_difference_at_zero ((wd.add_const 1).pow 2 |>.smul der) (by simp [vanishes])
    have neg := norm_difference_at_zero ((wd.sub_const 1).pow 2 |>.smul der) (by simp [vanishes])
    have rewriteValue (step) : (‖value step‖ * weight step - ‖value (-step)‖ * weight (-step)) / 2 =
        ((‖plus step‖ - ‖plus (-step)‖) - (‖minus step‖ - ‖minus (-step)‖)) / 8 := by
      simp only [plus, minus, norm_smul, Real.norm_eq_abs, abs_sq]
      ring
    simp_rw [rewriteValue]
    simpa [plus, minus, rate, vanishes] using (pos.sub neg).div_const 8
  · have normDer := der.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr vanishes))
    simp only [Real.sqrt_sq (norm_nonneg _)] at normDer
    have deriv := normDer.mul wd
    convert ((deriv.sub (reflected deriv)).div_const 2) using 1
    simp only [rate]
    ring

end Cartan.SymmetricWeightedNormVariation
