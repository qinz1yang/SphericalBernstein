import Cartan.Spec.cartan_quarter_frozen_trace_real_comparison
import Cartan.Proof.cartan_quarter_frozen_trace_real_comparison.Spatial

noncomputable section

namespace Cartan.Proof

open QuarterFrozenTrace QuarterTraceRealComparison

private theorem spatial_quotient_diff {num den : ℝ × ℝ → ℝ} {point : ℝ × ℝ}
    (numDiff : DifferentiableAt ℝ num point) (denDiff : DifferentiableAt ℝ den point)
    (nonzero : den point ≠ 0) : DifferentiableAt ℝ (fun arg => num arg / den arg) point := by
  simp only [div_eq_mul_inv]
  exact numDiff.mul (denDiff.inv nonzero)

set_option maxHeartbeats 800000 in
theorem cartan_quarter_frozen_trace_real_comparison :
    Cartan.Spec.cartan_quarter_frozen_trace_real_comparison := by
  intro jets dividerRegular moving sites chart envelope target htarget radial angularSq inside
  have regular := dividerRegular moving sites chart envelope
  have realQuotient (base sample first second : ℝ) (hsq : unitSquare first second) :
      quotient moving base sample first second =
        Complex.ofReal ((numerator moving sample first second).re / divider moving base first second) := by
    have realValue : numerator moving sample first second =
        Complex.ofReal (numerator moving sample first second).re :=
      Complex.ext rfl ((jets moving sites chart first second hsq).2.2.2 sample)
    rw [Complex.ofReal_div]
    exact congrArg (fun value : ℂ => value / (divider moving base first second : ℂ)) realValue
  have traceDiff (sample : ℝ) (hsample : sample ∈ Set.Icc (0 : ℝ) (1 / 4)) :
      DifferentiableAt ℝ (fun point : ℝ × ℝ => strippedTrace moving sample point.1 point.2)
        (radial, angularSq) := by
    obtain ⟨positive, dividerDiff⟩ := regular sample hsample radial angularSq inside
    have numeratorDiff := (jets moving sites chart radial angularSq inside).1 (sample : ℂ)
    apply spatial_quotient_diff
      (num := fun point : ℝ × ℝ => (numerator moving sample point.1 point.2).re)
      (den := fun point : ℝ × ℝ => divider moving sample point.1 point.2)
    · exact DifferentiableAt.comp (g := Complex.re)
        (f := fun point : ℝ × ℝ => numerator moving sample point.1 point.2)
        (radial, angularSq) (Complex.differentiable_re _) numeratorDiff
    · exact dividerDiff
    · exact positive.ne'
  have scalarNorm {sample value : ℝ}
      (hvalue : quotient moving target sample radial angularSq = (value : ℂ)) :
      ‖scalarCurve moving target radial angularSq sample‖ = |√(radial * angularSq) * value| := by
    simp only [scalarCurve, hvalue, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · exact ⟨(scalarNorm (realQuotient target target radial angularSq inside)).symm,
      (norm_traceGrad_cast (field := strippedTrace moving target) inside
        (realQuotient target target) (traceDiff target htarget)).symm⟩
  intro sample hsample
  let ratio : Field ℝ := fun first second =>
    divider moving sample first second / divider moving target first second
  have agree (first second : ℝ) (hsq : unitSquare first second) :
      quotient moving target sample first second =
        Complex.ofReal (ratio first second * strippedTrace moving sample first second) := by
    rw [realQuotient target sample first second hsq]
    apply congrArg Complex.ofReal
    exact (div_mul_div_cancel₀' (regular sample hsample first second hsq).1.ne' _ _).symm
  obtain ⟨samplePos, sampleDiff⟩ := regular sample hsample radial angularSq inside
  obtain ⟨targetPos, targetDiff⟩ := regular target htarget radial angularSq inside
  have ratioNonneg : 0 ≤ ratio radial angularSq := div_nonneg samplePos.le targetPos.le
  have ratioDiff : DifferentiableAt ℝ (fun point : ℝ × ℝ => ratio point.1 point.2)
      (radial, angularSq) := spatial_quotient_diff
        (num := fun point : ℝ × ℝ => divider moving sample point.1 point.2)
        (den := fun point : ℝ × ℝ => divider moving target point.1 point.2)
        sampleDiff targetDiff targetPos.ne'
  have bounds := (envelope target htarget radial angularSq inside).1 sample hsample
  change 0 < divider moving target radial angularSq ∧ ratio radial angularSq ≤ 32 ∧
    ‖ratioGradient ratio radial angularSq‖ ≤ 49152 at bounds
  have ratioBound : |ratio radial angularSq| ≤ 32 := by
    rw [abs_of_nonneg ratioNonneg]
    exact bounds.2.1
  constructor
  · rw [scalarNorm (agree radial angularSq inside)]
    calc
      _ = |ratio radial angularSq| * |√(radial * angularSq) * strippedTrace moving sample radial angularSq| := by
        rw [← abs_mul, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right ratioBound (abs_nonneg _)
  · have fieldDiff := traceDiff sample hsample
    have gradientNorm := norm_traceGrad_cast (frozen := quotient moving target sample)
      (field := fun first second => ratio first second * strippedTrace moving sample first second)
      inside agree (ratioDiff.mul fieldDiff)
    unfold gradientCurve
    rw [gradientNorm, traceGrad_product ratioDiff fieldDiff]
    calc
      _ ≤ ‖ratio radial angularSq • traceGrad (strippedTrace moving sample) radial angularSq‖ +
          ‖strippedTrace moving sample radial angularSq • ratioGradient ratio radial angularSq‖ :=
        norm_add_le _ _
      _ = |ratio radial angularSq| * ‖traceGrad (strippedTrace moving sample) radial angularSq‖ +
          ‖ratioGradient ratio radial angularSq‖ * |strippedTrace moving sample radial angularSq| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |strippedTrace _ _ _ _|]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ratioBound (norm_nonneg _))
        (mul_le_mul_of_nonneg_right bounds.2.2 (abs_nonneg _))

end Cartan.Proof
