import Cartan.Lib.FoldedBracketingAngular

noncomputable section

open Set Function
open scoped ContDiff NNReal

namespace Cartan.FoldedUniformSignedBox

open SharpContinuation

theorem fourfold_bound {height : Field ℝ} {top : ℝ} (bound : ℝ≥0)
    (cont : ContinuousOn (uncurry height) (univ ×ˢ labels)) (smooth : ChamberSmooth height)
    (odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label)
    (bounds : ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      |derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧
      |derivAxis 1 height (Real.log radius) label| ≤ bound) :
    LipschitzOnWith (4 * bound) (fun site : ℝ × ℝ => height (Real.log site.1) site.2)
      (Ioo (0 : ℝ) top ×ˢ labels) := by
  let edge := Real.pi / 6
  have edgePos : 0 < edge := by dsimp [edge]; positivity
  let pulled : ℝ × ℝ → ℝ := fun site => height (Real.log site.1) site.2
  have radial {label : ℝ} (hl : label ∈ Ioo 0 edge) :
      LipschitzOnWith bound (fun radius => pulled (radius, label)) (Ioo 0 top) := by
    apply (convex_Ioo (0 : ℝ) top).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun radius => derivAxis 0 height (Real.log radius) label / radius)
    · intro radius hr
      have timeDeriv : HasDerivAt (fun time => height time label)
          (derivAxis 0 height (Real.log radius) label) (Real.log radius) :=
        ((FoldedBracketingAngular.height_at smooth (Real.log radius) hl).comp
          (f := fun time : ℝ => (time, label)) (Real.log radius)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
      simpa only [pulled, comp_def, div_eq_mul_inv] using
        (timeDeriv.comp radius (Real.hasDerivAt_log hr.1.ne')).hasDerivWithinAt (s := Ioo 0 top)
    · intro radius hr
      exact (bounds radius hr label hl).1
  have angular {radius : ℝ} (hr : radius ∈ Ioo (0 : ℝ) top) :
      LipschitzOnWith bound (fun label => pulled (radius, label)) (Ioo 0 edge) := by
    apply (convex_Ioo (0 : ℝ) edge).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := derivAxis 1 height (Real.log radius))
    · intro label hl
      exact (FoldedBracketingAngular.height_deriv smooth (Real.log radius) hl).hasDerivWithinAt
    · intro label hl
      exact (bounds radius hr label hl).2
  have joint : LipschitzOnWith (bound + bound) pulled (Ioo 0 top ×ˢ Ioo 0 edge) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro ⟨radius, label⟩ first ⟨other, angle⟩ second
    calc
      _ ≤ dist (pulled (radius, label)) (pulled (other, label)) +
          dist (pulled (other, label)) (pulled (other, angle)) := dist_triangle ..
      _ ≤ (bound : ℝ) * dist radius other + bound * dist label angle :=
        add_le_add ((radial first.2).dist_le_mul _ first.1 _ second.1)
          ((angular second.1).dist_le_mul _ first.2 _ second.2)
      _ ≤ _ := by
        rw [NNReal.coe_add, add_mul, Prod.dist_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) bound.coe_nonneg)
          (mul_le_mul_of_nonneg_left (le_max_right ..) bound.coe_nonneg)
  obtain ⟨positive, lip, agree⟩ := joint.extend_real
  have onClosed {radius : ℝ} (hr : radius ∈ Ioo 0 top) :
      EqOn (height (Real.log radius)) (fun label => positive (radius, label)) (Icc 0 edge) := by
    have interiorEq : EqOn (height (Real.log radius)) (fun label => positive (radius, label)) (Ioo 0 edge) :=
      fun _ hl => agree (show (_, _) ∈ Ioo 0 top ×ˢ Ioo 0 edge from ⟨hr, hl⟩)
    apply interiorEq.of_subset_closure _ _ Ioo_subset_Icc_self (by rw [closure_Ioo edgePos.ne])
    · exact cont.comp (f := fun label : ℝ => (Real.log radius, label)) (continuous_const.prodMk continuous_id).continuousOn
        (fun label hl => ⟨mem_univ _, ⟨(neg_nonpos.mpr edgePos.le).trans hl.1, hl.2⟩⟩)
    · exact (lip.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let posPart : ℝ × ℝ → ℝ × ℝ := fun point => (point.1, max point.2 0)
  let negPart : ℝ × ℝ → ℝ × ℝ := fun point => (point.1, max (-point.2) 0)
  have posLip : LipschitzWith 1 posPart := by
    simpa [posPart] using LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_snd.max_const (0 : ℝ))
  have negLip : LipschitzWith 1 negPart := by
    simpa [negPart, Pi.neg_apply] using LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_snd.neg.max_const (0 : ℝ))
  let signed := fun point => positive (posPart point) - positive (negPart point)
  have signedLip : LipschitzWith (4 * bound) signed := by
    rw [show 4 * bound = (bound + bound) * 1 + (bound + bound) * 1 by ring]
    exact (lip.comp posLip).sub (lip.comp negLip)
  have agrees (radius : ℝ) (hr : radius ∈ Ioo 0 top) (label : ℝ) (valid : label ∈ labels) :
      signed (radius, label) = height (Real.log radius) label := by
    have zeroValid : (0 : ℝ) ∈ labels := ⟨neg_nonpos.mpr edgePos.le, edgePos.le⟩
    have atZero := odd (Real.log radius) 0 zeroValid
    rw [neg_zero] at atZero
    have zeroVal : height (Real.log radius) 0 = 0 := by linarith
    have zeroEq : positive (radius, 0) = 0 :=
      (onClosed hr (show 0 ∈ Icc (0 : ℝ) edge from ⟨le_rfl, edgePos.le⟩)).symm.trans zeroVal
    dsimp only [signed, posPart, negPart]
    rcases le_total 0 label with pos | neg
    · rw [max_eq_left pos, max_eq_right (neg_nonpos.mpr pos), zeroEq, sub_zero]
      exact (onClosed hr ⟨pos, valid.2⟩).symm
    · have angleEq : positive (radius, -label) = height (Real.log radius) (-label) :=
        (onClosed hr (show -label ∈ Icc 0 edge from
          ⟨neg_nonneg.mpr neg, by simpa only [neg_neg] using neg_le_neg (show -edge ≤ label from valid.1)⟩)).symm
      rw [max_eq_right neg, max_eq_left (neg_nonneg.mpr neg), zeroEq, angleEq, odd _ _ valid, zero_sub, neg_neg]
  rintro ⟨radius, label⟩ first ⟨other, angle⟩ second
  simpa only [agrees _ first.1 _ first.2, agrees _ second.1 _ second.2] using
    signedLip (radius, label) (other, angle)

end Cartan.FoldedUniformSignedBox
