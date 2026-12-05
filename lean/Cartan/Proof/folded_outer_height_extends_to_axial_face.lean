import Cartan.Spec.folded_outer_height_extends_to_axial_face
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedAxialRadiusExtension
import Cartan.Lib.FoldedBracketingCoefficients

noncomputable section

open Set Function

namespace Cartan.Proof

open SharpContinuation FoldedAxialBarrierContact

private theorem outer_extension_of_collar {height : Field ℝ} {value : ℝ × ℝ → ℝ}
    (extension : ExtendsHeight height value)
    (cont : ContinuousOn (uncurry height) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label) :
    ∃ extended : Field ℝ, ContinuousOn (uncurry extended) (Ici (0 : ℝ) ×ˢ labels) ∧
      ∀ time : ℝ, ∀ label ∈ labels, extended (Real.exp time) label = height time label := by
  let cut : ℝ := 3 / 8
  have cutPos : 0 < cut := by norm_num [cut]
  have wallNonneg : 0 ≤ Real.pi / 6 := by positivity
  let signed : Field ℝ := fun radius label =>
    value (radius, max label 0) - value (radius, max (-label) 0)
  have recover (radius label : ℝ) (positive : 0 < radius) (small : radius ≤ cut)
      (inside : label ∈ labels) : signed radius label = height (Real.log radius) label := by
    have atAngle (angle : ℝ) (member : angle ∈ Icc 0 (Real.pi / 6)) :
        value (radius, angle) = height (Real.log radius) angle := by
      have agree := extension.2 (Real.log radius) angle
      rw [Real.exp_log positive] at agree
      exact agree ⟨⟨positive.le, small⟩, member⟩
    have zeroLabel : (0 : ℝ) ∈ labels := ⟨neg_nonpos.mpr wallNonneg, wallNonneg⟩
    have atZero : height (Real.log radius) 0 = 0 := by
      have opposite := odd (Real.log radius) 0 zeroLabel
      rw [neg_zero] at opposite
      linarith
    have center := atAngle 0 ⟨le_rfl, wallNonneg⟩
    unfold signed
    rcases le_total 0 label with nonneg | nonpos
    · rw [max_eq_left nonneg, max_eq_right (neg_nonpos.mpr nonneg),
        atAngle label ⟨nonneg, inside.2⟩, center, atZero, sub_zero]
    · rw [max_eq_right nonpos, max_eq_left (neg_nonneg.mpr nonpos), center, atZero,
        atAngle (-label) ⟨neg_nonneg.mpr nonpos, by linarith [inside.1]⟩,
        odd _ label inside, zero_sub, neg_neg]
  let domain := Ici (0 : ℝ) ×ˢ labels
  have foldedCont (angle : ℝ × ℝ → ℝ) (angleCont : Continuous angle)
      (upper : ∀ site ∈ domain, angle site ≤ Real.pi / 6) :
      ContinuousOn (fun site => value (min site.1 cut, max (angle site) 0)) domain :=
    extension.1.comp ((continuous_fst.min continuous_const).prodMk
      (angleCont.max continuous_const)).continuousOn (fun site inside =>
        ⟨⟨le_min inside.1 cutPos.le, min_le_right ..⟩,
          ⟨le_max_right .., max_le (upper site inside) wallNonneg⟩⟩)
  have faceCont : ContinuousOn (fun site => signed (min site.1 cut) site.2) domain :=
    (foldedCont Prod.snd continuous_snd (fun _ inside => inside.2.2)).sub
      (foldedCont (fun site => -site.2) continuous_snd.neg
        (fun _ inside => by linarith [inside.2.1]))
  have heightCont (time : ℝ × ℝ → ℝ) (timeCont : Continuous time) :
      ContinuousOn (fun site => height (time site) site.2) domain :=
    cont.comp (timeCont.prodMk continuous_snd).continuousOn (fun _ inside => ⟨mem_univ _, inside.2⟩)
  have logCont : Continuous (fun site : ℝ × ℝ => Real.log (max site.1 cut)) :=
    (continuous_fst.max continuous_const).log fun _ => (cutPos.trans_le (le_max_right ..)).ne'
  refine ⟨fun radius label => signed (min radius cut) label +
    (height (Real.log (max radius cut)) label - height (Real.log cut) label),
    faceCont.add ((heightCont _ logCont).sub (heightCont _ continuous_const)), ?_⟩
  intro time label inside
  change signed (min (Real.exp time) cut) label + _ = _
  rw [recover _ label (lt_min (Real.exp_pos _) cutPos) (min_le_right ..) inside]
  rcases le_total (Real.exp time) cut with small | large
  · simp [min_eq_left small, max_eq_right small]
  · simp [min_eq_right large, max_eq_left large]

theorem folded_outer_height_extends_to_axial_face : Cartan.Spec.folded_outer_height_extends_to_axial_face := by
  intro moving dim lower param tube rows cap sectionMap buffer base height presentation
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters lower).1
  obtain ⟨bound, nonneg, chart⟩ := FoldedAxialRadiusDerivatives.derivative_bounds tube rows cap buffer
  obtain ⟨value, extension⟩ := FoldedAxialRadiusExtension.of_partial_bounds
    (bound := 1 / √param + 2 * bound) (by positivity) presentation.continuousHeight
    presentation.smoothHeight (by
      intro radius hr label hl
      obtain ⟨radial, angular, regular⟩ := chart radius hr label hl
      have both := FoldedAxialRadiusSlope.partial_bounds positive hr.1 hl presentation.jet radial angular regular
      exact ⟨both.1, both.2.trans (by linarith [show 0 ≤ 1 / √param by positivity])⟩)
  exact outer_extension_of_collar extension presentation.continuousHeight presentation.odd

end Cartan.Proof
