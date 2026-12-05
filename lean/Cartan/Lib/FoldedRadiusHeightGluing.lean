import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace Cartan.FoldedRadiusHeightGluing

open SharpContinuation

theorem glue_boxes {height : Field ℝ}
    (boxes : ∀ top : ℝ, ∃ (value : ℝ × ℝ → ℝ) (constant : ℝ≥0), LipschitzWith constant value ∧
      ∀ radius ∈ Ioo (0 : ℝ) top, ∀ label ∈ labels, value (radius, label) = height (Real.log radius) label) :
    ∃ value : ℝ × ℝ → ℝ, LocallyLipschitz value ∧
      (∀ radius label, value (-radius, label) = value (radius, label)) ∧
      ∀ radius > (0 : ℝ), ∀ label ∈ labels, value (radius, label) = height (Real.log radius) label := by
  let edge := Real.pi / 6
  let clamp := fun angle : ℝ => min edge (max (-edge) angle)
  have clampMem (angle : ℝ) : clamp angle ∈ labels :=
    ⟨le_min (by dsimp [edge]; linarith [Real.pi_pos]) (le_max_left ..), min_le_left ..⟩
  let fold : ℝ × ℝ → ℝ × ℝ := fun point => (|point.1|, clamp point.2)
  have absLip : LipschitzWith 1 (fun point : ℝ × ℝ => |point.1|) := by
    simpa only [one_mul, Function.comp_def, Real.norm_eq_abs] using
      (lipschitzWith_one_norm (E := ℝ)).comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  have foldLip : LipschitzWith 1 fold := by
    simpa only [max_self] using absLip.prodMk ((LipschitzWith.prod_snd.const_max (-edge)).const_min edge)
  obtain ⟨near, nearK, nearLip, nearReads⟩ := boxes 1
  let value : ℝ × ℝ → ℝ := fun point => if point.1 = 0 then near (0, clamp point.2)
    else height (Real.log |point.1|) (clamp point.2)
  refine ⟨value, ?_, ?_, ?_⟩
  · intro site
    let top := |site.1| + 2
    have above : 1 < top := by dsimp [top]; linarith [abs_nonneg site.1]
    obtain ⟨chart, chartK, chartLip, chartReads⟩ := boxes top
    have atZero (label : ℝ) (valid : label ∈ labels) : near (0, label) = chart (0, label) := by
      have eqOpen : EqOn (fun rad => near (rad, label)) (fun rad => chart (rad, label)) (Ioo (0 : ℝ) 1) := by
        intro rad inside
        exact (nearReads _ inside _ valid).trans (chartReads _ ⟨inside.1, inside.2.trans above⟩ _ valid).symm
      apply eqOpen.closure (nearLip.continuous.comp (continuous_id.prodMk continuous_const))
        (chartLip.continuous.comp (continuous_id.prodMk continuous_const))
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    let patch := {p : ℝ × ℝ | |p.1| < top}
    have neighborhood : patch ∈ 𝓝 site :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
        (show |site.1| < top by dsimp [top]; linarith)
    have agree : EqOn value (chart ∘ fold) patch := by
      rintro ⟨radius, label⟩ inside
      change |radius| < top at inside
      by_cases zero : radius = 0
      · subst radius
        simpa [value, fold] using atZero (clamp label) (clampMem label)
      · simpa [value, fold, zero] using (chartReads _ ⟨abs_pos.mpr zero, inside⟩ _ (clampMem label)).symm
    refine ⟨chartK * 1, patch, neighborhood, ?_⟩
    intro first hf second hs
    rw [agree hf, agree hs]
    exact (chartLip.comp foldLip) first second
  · intro radius label
    simp [value]
  · intro radius positive label valid
    have left : -edge ≤ label := valid.1
    have right : label ≤ edge := valid.2
    simp only [value, ite_eq_right positive.ne', abs_of_pos positive, clamp, max_eq_right left, min_eq_right right]

end Cartan.FoldedRadiusHeightGluing
