import Cartan.Spec.folded_binding_scalar_quotient_comparison

namespace Cartan.Proof

open Set FoldedBindingBarrierComparison

private theorem bindingHalfLabels {angle : ℝ} (ha : angle ∈ Icc 0 (Real.pi / 6)) :
    angle ∈ SharpContinuation.labels :=
  ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩

private theorem bindingShapeRange {angle : ℝ} (ha : angle ∈ Icc 0 (Real.pi / 6)) :
    1 ≤ shape angle ∧ shape angle ≤ 5 := by
  have lower : 0 ≤ Real.sin (3 * angle) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
  have upper := Real.sin_le_one (3 * angle)
  unfold shape
  constructor
  · nlinarith [mul_nonneg lower (sub_nonneg.mpr upper)]
  · nlinarith [sq_nonneg (1 - Real.sin (3 * angle))]

theorem folded_binding_scalar_quotient_comparison : Cartan.Spec.folded_binding_scalar_quotient_comparison := by
  intro height continuousHeight oddHeight smallHeight decay cap boundary _ interface
  let limit : ℝ := max boundary (2 / 2 ^ 30)
  have limitPos : 0 < limit :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 2 ^ 30) (le_max_right _ _)
  obtain ⟨start, tail⟩ := decay limit limitPos
  let quotient (point : ℝ × ℝ) := |height point.1 point.2| / shape point.2
  have shapePos {angle : ℝ} (ha : angle ∈ Icc 0 (Real.pi / 6)) : 0 < shape angle :=
    zero_lt_one.trans_le (bindingShapeRange ha).1
  have quotientLeHeight (time angle : ℝ) (ha : angle ∈ Icc 0 (Real.pi / 6)) :
      quotient (time, angle) ≤ |height time angle| :=
    (div_le_iff₀ (shapePos ha)).2 (le_mul_of_one_le_right (abs_nonneg _) (bindingShapeRange ha).1)
  have seam (time : ℝ) : height time 0 = 0 := by
    have reflected := oddHeight time 0 (bindingHalfLabels ⟨le_rfl, by positivity⟩)
    rw [neg_zero] at reflected
    linarith
  have quotientBound (time angle : ℝ) (hr : 11 ≤ Real.exp time) (ha : angle ∈ Icc 0 (Real.pi / 6)) :
      quotient (time, angle) ≤ limit := by
    by_contra! violation
    let edge := max time start
    let box : Set (ℝ × ℝ) := Icc (Real.log 11) edge ×ˢ Icc 0 (Real.pi / 6)
    have inBox : (time, angle) ∈ box :=
      ⟨⟨(Real.log_le_iff_le_exp (by norm_num)).2 hr, le_max_left _ _⟩, ha⟩
    have compactBox : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have heightOnBox : ContinuousOn (Function.uncurry height) box :=
      continuousHeight.mono (fun point hp => ⟨mem_univ _, bindingHalfLabels hp.2⟩)
    have shapeCont : Continuous (fun point : ℝ × ℝ => shape point.2) := by
      unfold shape
      fun_prop
    have quotientCont : ContinuousOn quotient box :=
      heightOnBox.abs.div shapeCont.continuousOn (fun point hp => (shapePos hp.2).ne')
    obtain ⟨peak, hpeak, maximal⟩ := compactBox.exists_isMaxOn ⟨_, inBox⟩ quotientCont
    have above : limit < quotient peak := violation.trans_le (isMaxOn_iff.mp maximal _ inBox)
    have peakAngle : peak.2 ∈ Icc 0 (Real.pi / 6) := hpeak.2
    have peakRadius : 11 < Real.exp peak.1 := by
      apply lt_of_le_of_ne ((Real.log_le_iff_le_exp (by norm_num)).1 hpeak.1.1)
      intro heq
      have atInterface := interface peak.1 peak.2 (mem_singleton_iff.mpr heq.symm) (bindingHalfLabels peakAngle)
      exact above.not_ge ((quotientLeHeight _ _ peakAngle).trans (atInterface.trans (le_max_left _ _)))
    have peakPositive : 0 < peak.2 := by
      apply lt_of_le_of_ne peakAngle.1
      intro heq
      have vanishes : height peak.1 peak.2 = 0 := by rw [← heq, seam]
      have zeroPeak : quotient peak = 0 := by simp [quotient, vanishes]
      exact (limitPos.trans above).ne' zeroPeak
    have maxAll (other label : ℝ) (hr' : 11 ≤ Real.exp other) (hl : label ∈ Icc 0 (Real.pi / 6)) :
        quotient (other, label) ≤ quotient peak := by
      by_cases inside : other ≤ edge
      · exact isMaxOn_iff.mp maximal _ ⟨⟨(Real.log_le_iff_le_exp (by norm_num)).2 hr', inside⟩, hl⟩
      · have afterStart : start ≤ other := (le_max_right time start).trans (le_of_lt (lt_of_not_ge inside))
        exact (quotientLeHeight other label hl).trans ((tail other label afterStart hl).trans above.le)
    obtain ⟨sign, hsign, peakSign, signLe⟩ : ∃ sign : ℝ, sign ∈ ({-1, 1} : Set ℝ) ∧
        sign * height peak.1 peak.2 = |height peak.1 peak.2| ∧ ∀ value : ℝ, sign * value ≤ |value| := by
      by_cases nonneg : 0 ≤ height peak.1 peak.2
      · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg nonneg], fun value => by simpa using le_abs_self value⟩
      · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_neg (lt_of_not_ge nonneg)],
          fun value => by simpa using neg_le_abs value⟩
    have contact : signedContact height sign (quotient peak) peak.1 peak.2 := by
      refine ⟨hsign, limitPos.trans above, peakRadius, ⟨peakPositive, peakAngle.2⟩, ?_, ?_⟩
      · exact peakSign.trans (div_mul_cancel₀ _ (shapePos peakAngle).ne').symm
      · intro other label hr' hl
        exact (signLe _).trans ((div_le_iff₀ (shapePos hl)).1 (maxAll other label hr' hl))
    have smallPeak : quotient peak ≤ 1 / 2 ^ 20 := calc
      quotient peak ≤ |height peak.1 peak.2| := quotientLeHeight _ _ peakAngle
      _ ≤ 1 / 2 ^ 23 := smallHeight _ _ (bindingHalfLabels peakAngle)
      _ ≤ (1 : ℝ) / 2 ^ 20 := by norm_num
    exact above.not_ge ((cap _ _ _ _ contact smallPeak).trans (le_max_right _ _))
  have halfBound (time angle : ℝ) (hr : 11 ≤ Real.exp time) (ha : angle ∈ Icc 0 (Real.pi / 6)) :
      |height time angle| ≤ 5 * limit := calc
    |height time angle| ≤ limit * shape angle := (div_le_iff₀ (shapePos ha)).1 (quotientBound time angle hr ha)
    _ ≤ limit * 5 := mul_le_mul_of_nonneg_left (bindingShapeRange ha).2 limitPos.le
    _ = 5 * limit := mul_comm _ _
  intro time label hr hl
  by_cases nonneg : 0 ≤ label
  · exact halfBound time label hr ⟨nonneg, hl.2⟩
  · have reflected : -label ∈ Icc 0 (Real.pi / 6) := ⟨by linarith, by linarith [hl.1]⟩
    simpa only [oddHeight time label hl, abs_neg] using halfBound time (-label) hr reflected

end Cartan.Proof
