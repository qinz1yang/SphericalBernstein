import Cartan.Lib.FoldedGateHeightBoxes
import Cartan.Lib.FoldedHeightWallExtension
import Cartan.Lib.FoldedRadiusHeightGluing
import Cartan.Lib.ScalarElliptic.Calculus.Compactness.ArzelaAscoli

noncomputable section

open Set Filter Function Topology Metric
open scoped NNReal ContDiff

namespace Cartan.FoldedGateHeightSubsequence

open Folded FoldedCenterPreparation SharpContinuation FoldedGateHeightBoxes

abbrev Plane := ℝ × ℝ

def OnRadiusBoxes (heights : ℕ → Field ℝ) (height : Field ℝ) : Prop :=
  ∀ top epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
    ∀ time label, Real.exp time ≤ top → label ∈ labels → dist (heights index time label) (height time label) < epsilon

theorem OnRadiusBoxes.pointwise {heights : ℕ → Field ℝ} {height : Field ℝ}
    (convergence : OnRadiusBoxes heights height) (time : ℝ) {label : ℝ} (valid : label ∈ labels) :
    Tendsto (fun index => heights index time label) atTop (𝓝 (height time label)) :=
  Metric.tendsto_nhds.mpr fun epsilon positive => (convergence (Real.exp time) epsilon positive).mono
    fun _ uniform => uniform time label le_rfl valid

private def positiveSite (site : Plane) : Plane := (|site.1|, min edge (max site.2 0))

private def flipSite (site : Plane) : Plane := (site.1, -site.2)

private theorem positiveLip : LipschitzWith 1 positiveSite := by
  have radial : LipschitzWith 1 (fun site : Plane => |site.1|) := by
    simpa only [one_mul, comp_def, Real.norm_eq_abs] using
      (lipschitzWith_one_norm (E := ℝ)).comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  exact max_self (1 : ℝ≥0) ▸ radial.prodMk ((LipschitzWith.prod_snd.max_const (0 : ℝ)).const_min edge)

private theorem flipLip : LipschitzWith 1 flipSite := by
  change LipschitzWith 1 (fun site : Plane => (site.1, -site.2))
  simpa only [max_self, Pi.neg_apply] using
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).prodMk LipschitzWith.prod_snd.neg

private theorem positiveMem {top : ℝ} {site : Plane} (inside : |site.1| < top) :
    positiveSite site ∈ Icc (0 : ℝ) top ×ˢ Icc 0 edge :=
  ⟨⟨abs_nonneg _, inside.le⟩, le_min (by unfold edge; positivity) (le_max_right ..), min_le_left ..⟩

theorem extract {moving : MovingData} {dim : ℕ} {rows : BandRows} {force : Vec (dim + 6) → ℝ}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    {heights : ℕ → Field ℝ} {maps : ℕ → SphereMap dim} {times : ℕ → ℝ}
    (solutions : ∀ index, Solution dim (roundSection moving rows) force (times index) (maps index) (heights index))
    (gates : ∀ index, ClosedJet (parameter dim) (roundSection moving rows) (heights index)) :
    ∃ (subseq : ℕ → ℕ) (height : Field ℝ), StrictMono subseq ∧ Continuous (uncurry height) ∧
      (∀ time label, label ∈ labels → height time (-label) = -height time label) ∧
      (∀ time label, label ∈ labels → |height time label| ≤ 1 / 2 ^ 23) ∧
      (∃ value : Plane → ℝ, LocallyLipschitz value ∧ ∀ time label, height time label = value (Real.exp time, label)) ∧
      OnRadiusBoxes (heights ∘ subseq) height := by
  classical
  choose bound partials using uniform_partials positive tube cap buffer
  have represent (index : ℕ) := FoldedRadiusHeightGluing.glue_boxes (height := heights index) (fun top =>
    FoldedHeightWallExtension.exists_box_extension (bound top).2 (solutions index).continuousHeight
      (solutions index).smoothHeight (solutions index).odd (partials top _ (gates index)))
  choose reps regular _ reads using represent
  let plain := fun index => reps index ∘ positiveSite
  let family : ℕ → C(Plane, ℝ) := fun index =>
    ⟨fun site => plain index site - plain index (flipSite site),
      ((regular index).continuous.comp positiveLip.continuous).sub
        (((regular index).continuous.comp positiveLip.continuous).comp flipLip.continuous)⟩
  have edgePos : 0 < edge := by unfold edge; positivity
  have onBox (top : ℝ) (hp : 0 < top) : ∃ common : ℝ≥0, ∀ index,
      LipschitzOnWith common (family index) {site : Plane | |site.1| < top} := by
    let domain := Ioo (0 : ℝ) top ×ˢ Ioo 0 edge
    have closed : closure domain = Icc (0 : ℝ) top ×ˢ Icc 0 edge := by
      dsimp only [domain]; rw [closure_prod_eq, closure_Ioo hp.ne, closure_Ioo edgePos.ne]
    let factor := bound top + bound top
    refine ⟨factor + factor, fun index => ?_⟩
    have onOpen : LipschitzOnWith factor (reps index) domain := by
      have agree (site : Plane) (mem : site ∈ domain) : reps index site = heights index (Real.log site.1) site.2 :=
        reads index _ mem.1.1 _ ⟨(neg_nonpos.mpr edgePos.le).trans mem.2.1.le, mem.2.2.le⟩
      intro first hf second hs
      rw [agree first hf, agree second hs]
      exact positive_lipschitz (solutions index).smoothHeight (partials top _ (gates index)) hf hs
    have onClosed := onOpen.closure (regular index).continuous.continuousOn
    rw [closed] at onClosed
    let strip := {site : Plane | |site.1| < top}
    have plainLip : LipschitzOnWith factor (plain index) strip := by
      simpa only [mul_one, plain, strip] using onClosed.comp (positiveLip.lipschitzOnWith (s := strip))
        (fun _ mem => positiveMem mem)
    have flipped : LipschitzOnWith factor (plain index ∘ flipSite) strip := by
      simpa only [mul_one] using plainLip.comp (flipLip.lipschitzOnWith (s := strip)) (fun _ mem => mem)
    exact plainLip.sub flipped
  have readFamily (index : ℕ) (time label : ℝ) (hl : label ∈ labels) :
      family index (Real.exp time, label) = heights index time label := by
    have hzero := (solutions index).odd time 0 ⟨(neg_nonpos.mpr edgePos.le), edgePos.le⟩
    rw [neg_zero] at hzero
    have zeroVal : heights index time 0 = 0 := by linarith
    have read (angle : ℝ) (valid : angle ∈ labels) : reps index (Real.exp time, angle) = heights index time angle := by
      simpa only [Real.log_exp] using reads index _ (Real.exp_pos time) angle valid
    have atZero := (read 0 ⟨neg_nonpos.mpr edgePos.le, edgePos.le⟩).trans zeroVal
    change reps index (|Real.exp time|, min edge (max label 0)) -
      reps index (|Real.exp time|, min edge (max (-label) 0)) = _
    rw [abs_of_pos (Real.exp_pos time)]
    rcases le_total 0 label with pos | neg
    · rw [max_eq_left pos, min_eq_right hl.2, max_eq_right (neg_nonpos.mpr pos), min_eq_right edgePos.le, atZero,
        sub_zero, read _ hl]
    · have valid : -label ∈ labels := ⟨by linarith [hl.2], by linarith [hl.1]⟩
      rw [max_eq_right neg, min_eq_right edgePos.le, atZero, max_eq_left (neg_nonneg.mpr neg), min_eq_right valid.2,
        read _ valid, (solutions index).odd time label hl, zero_sub, neg_neg]
  have equi : Equicontinuous (fun index => (family index : Plane → ℝ)) := by
    intro site
    let top := |site.1| + 1
    obtain ⟨common, lip⟩ := onBox top (by dsimp [top]; positivity)
    have inside : |site.1| < top := lt_add_one _
    apply Metric.equicontinuousAt_of_continuity_modulus (fun other => (common : ℝ) * dist site other)
    · have cont : Continuous (fun other : Plane => (common : ℝ) * dist site other) :=
        continuous_const.mul (continuous_const.dist continuous_id)
      simpa using cont.tendsto site
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds inside]
      with other mem index using (lip index).dist_le_mul site inside other mem
  have bounded (site : Plane) : BddAbove (range fun index => |family index site|) := by
    let top := |site.1| + 1
    obtain ⟨common, lip⟩ := onBox top (by dsimp [top]; positivity)
    let zeroSite := (site.1, (0 : ℝ))
    have zeroVal (index : ℕ) : family index zeroSite = 0 := by simp [family, flipSite, zeroSite]
    refine ⟨(common : ℝ) * dist site zeroSite, ?_⟩
    rintro _ ⟨index, rfl⟩
    have inside : |site.1| < top := lt_add_one _
    simpa only [zeroVal, Real.dist_eq, sub_zero] using
      (lip index).dist_le_mul site inside zeroSite (show |site.1| < top from inside)
  obtain ⟨subseq, limit, increasing, convergence⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.arzelaAscoli_subseq_tendstoUniformlyOnCompacts family equi bounded
  let height : Field ℝ := fun time label => limit (Real.exp time, label)
  have boxes : OnRadiusBoxes (heights ∘ subseq) height := by
    intro top epsilon hp
    have conv := convergence (Icc (0 : ℝ) top ×ˢ labels) (isCompact_Icc.prod isCompact_Icc)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv epsilon hp] with index estimate time label bound valid
    simpa only [comp_apply, height, dist_comm (heights _ _ _), readFamily _ _ _ valid] using
      estimate (Real.exp time, label) ⟨⟨(Real.exp_pos _).le, bound⟩, valid⟩
  have limPoint (site : Plane) : Tendsto (fun index => family (subseq index) site) atTop (𝓝 (limit site)) :=
    (convergence {site} isCompact_singleton).tendsto_at (mem_singleton site)
  have limLip : LocallyLipschitz (limit : Plane → ℝ) := by
    intro site
    let top := |site.1| + 1
    obtain ⟨common, lip⟩ := onBox top (by dsimp [top]; positivity)
    have inside : |site.1| < top := lt_add_one _
    refine ⟨common, {other : Plane | |other.1| < top},
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds inside, ?_⟩
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro first hf second hs
    exact le_of_tendsto ((limPoint first).dist (limPoint second)) (.of_forall fun index =>
      (lip (subseq index)).dist_le_mul first hf second hs)
  refine ⟨subseq, height, increasing, limit.continuous.comp ((Real.continuous_exp.comp continuous_fst).prodMk continuous_snd), ?_, ?_,
    ⟨limit, limLip, fun _ _ => rfl⟩, boxes⟩
  · intro time label valid
    have negValid : -label ∈ labels := ⟨by linarith [valid.2], by linarith [valid.1]⟩
    apply tendsto_nhds_unique (boxes.pointwise time negValid)
    exact (boxes.pointwise time valid).neg.congr (fun index => ((solutions (subseq index)).odd time label valid).symm)
  · intro time label valid
    exact le_of_tendsto (boxes.pointwise time valid).abs (.of_forall fun index => (gates (subseq index)).1 time label valid)

end Cartan.FoldedGateHeightSubsequence
