import Cartan.Lib.PatchHausdorffInjectiveArea
import Cartan.Lib.EquatorLatitudeCompactCharts

noncomputable section

open Set MeasureTheory Filter Topology Metric Function
open scoped ENNReal ContDiff

namespace Cartan.EmbeddedPatchWeightedHausdorff

open Cartan.Round Cartan.PatchHausdorffArea

theorem measurable_cut {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (hp : MeasurableSet piece) (hc : ContinuousOn chart piece) {target : Set (Vec amb)}
    (ht : MeasurableSet target) : MeasurableSet (chart ⁻¹' target ∩ piece) := by
  classical
  let extension := piece.piecewise chart 0
  have he : Measurable extension := hc.measurable_piecewise continuous_zero.continuousOn hp
  have eqn : chart ⁻¹' target ∩ piece = extension ⁻¹' target ∩ piece := by
    ext point
    by_cases hb : point ∈ piece <;> simp [extension, hb]
  rw [eqn]; exact (he ht).inter hp

theorem chart_mass {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (hp : MeasurableSet piece) (hc : ∀ base ∈ piece, DifferentiableAt ℝ chart base)
    (hd : ∀ base ∈ piece, Injective (fderiv ℝ chart base)) (hi : InjOn chart piece) :
    μH[(dim : ℝ)] (chart '' piece) = ∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet ∂μH[(dim : ℝ)] := by
  simpa only [finrank_euclideanSpace_fin] using injective_area_formula_of_injective_derivative hp
    (fun base hb => (hc base hb).hasFDerivAt.hasFDerivWithinAt) hd hi

theorem weighted_chart {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (hp : MeasurableSet piece) (hc : ∀ base ∈ piece, ContDiffAt ℝ 1 chart base)
    (hd : ∀ base ∈ piece, Injective (fderiv ℝ chart base)) (hi : InjOn chart piece)
    {weight : Vec amb → ℝ≥0∞} (hw : ContinuousOn weight (chart '' piece)) :
    ∫⁻ pt in chart '' piece, weight pt ∂μH[(dim : ℝ)] = ∫⁻ base in piece,
      ENNReal.ofReal (fderiv ℝ chart base).normDet * weight (chart base) ∂μH[(dim : ℝ)] := by
  let source : Measure (Vec dim) := μH[(dim : ℝ)]
  let ambient : Measure (Vec amb) := μH[(dim : ℝ)]
  let jac := fun base => ENNReal.ofReal (fderiv ℝ chart base).normDet
  have hcont : ContinuousOn chart piece := fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have hj : ContinuousOn jac piece := fun x hx => (ENNReal.continuous_ofReal.continuousAt.comp
    (continuous_normDet.continuousAt.comp ((hc x hx).continuousAt_fderiv (by simp)))).continuousWithinAt
  have imageMeas := hp.image_of_continuousOn_injOn hcont hi
  have hmap : AEMeasurable chart ((source.restrict piece).withDensity jac) :=
    (hcont.aemeasurable hp).mono_ac (withDensity_absolutelyContinuous _ _)
  have hm : ((source.restrict piece).withDensity jac).map chart = ambient.restrict (chart '' piece) := by
    ext target ht
    have hcut := measurable_cut hp hcont ht
    have hpre : NullMeasurableSet (chart ⁻¹' target) (source.restrict piece) :=
      (hcont.aemeasurable hp).nullMeasurableSet_preimage ht
    rw [Measure.map_apply_of_aemeasurable hmap ht, withDensity_apply₀ _ hpre,
      Measure.restrict_restrict₀ hpre, Measure.restrict_apply ht, ← image_preimage_inter]
    exact (chart_mass hcut (fun base hb => (hc base hb.2).differentiableAt (by simp))
      (fun base hb => hd base hb.2) (hi.mono inter_subset_right)).symm
  change (∫⁻ pt, weight pt ∂ambient.restrict (chart '' piece)) = _
  rw [← hm]
  have hweight : AEMeasurable weight (((source.restrict piece).withDensity jac).map chart) :=
    hm ▸ hw.aemeasurable imageMeas
  rw [lintegral_map' hweight hmap]
  exact lintegral_withDensity_eq_lintegral_mul₀' (hj.aemeasurable hp) (hweight.comp_aemeasurable hmap)

theorem compact_gluing {dim amb : ℕ} {surface : Set (Vec amb)} (hc : IsCompact surface)
    (hreg : Regular dim surface) {deform : Vec amb → Vec amb} (hcont : ContinuousOn deform surface)
    (hinj : InjOn deform surface) (weight : Vec amb → ℝ≥0∞)
    (hcharts : ∀ {chart : Vec dim → Vec amb} {domain}, ParametrizesOn surface chart domain →
      ∀ piece, MeasurableSet piece → piece ⊆ domain →
        μH[(dim : ℝ)] (deform '' (chart '' piece)) = ∫⁻ pt in chart '' piece, weight pt ∂μH[(dim : ℝ)]) :
    μH[(dim : ℝ)] (deform '' surface) = ∫⁻ pt in surface, weight pt ∂μH[(dim : ℝ)] := by
  classical
  let good := fun region : Set (Vec amb) => MeasurableSet region ∧ region ⊆ surface ∧
    ∀ sub, MeasurableSet sub → sub ⊆ region →
      μH[(dim : ℝ)] (deform '' sub) = ∫⁻ pt in sub, weight pt ∂μH[(dim : ℝ)]
  suffices assembled : ∃ region, surface ⊆ region ∧ good region from by
    obtain ⟨region, hsub, -, -, hformula⟩ := assembled
    exact hformula surface hc.measurableSet hsub
  apply hc.induction_on (p := fun part => ∃ region, part ⊆ region ∧ good region)
  · exact ⟨∅, Subset.rfl, MeasurableSet.empty, empty_subset _, fun _ _ hs => by simp [subset_empty_iff.mp hs]⟩
  · rintro _ _ hsub ⟨region, hr, hg⟩; exact ⟨region, hsub.trans hr, hg⟩
  · rintro _ _ ⟨left, hsl, hml, hls, hl⟩ ⟨right, hsr, hmr, hrs, hr⟩
    refine ⟨left ∪ right, union_subset_union hsl hsr, hml.union hmr, union_subset hls hrs, ?_⟩
    intro sub hm hs
    let first := sub ∩ left
    let second := sub \ left
    have hfirst : first ⊆ left := inter_subset_right
    have hsecond : second ⊆ right := fun _ hx => (hs hx.1).resolve_left hx.2
    have hdisj : Disjoint first second := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have heq : sub = first ∪ second := by dsimp [first, second]; exact (inter_union_sdiff sub left).symm
    have hmsecond := hm.diff hml
    have hssecond := hsecond.trans hrs
    rw [heq, image_union, measure_union (hdisj.image hinj (hfirst.trans hls) hssecond)
      (hmsecond.image_of_continuousOn_injOn (hcont.mono hssecond) (hinj.mono hssecond)),
      lintegral_union hmsecond hdisj, hl first (hm.inter hml) hfirst, hr second hmsecond hsecond]
  intro pt hpt
  obtain ⟨patch, hpatch⟩ := hreg pt hpt
  obtain ⟨domain, center, radius, hparam, hsub, hnhds⟩ := EquatorLatitudeArea.compact_chart_neighborhood hpatch
  let ballPiece := closedBall center radius
  have hbp : MeasurableSet ballPiece := isClosed_closedBall.measurableSet
  have hcp := hparam.2.1.continuousOn.mono hsub
  have hip : InjOn patch.chart domain := injOn_iff_injective.mpr hparam.2.2.2.1.injective
  have hpiece := hbp.image_of_continuousOn_injOn hcp (hip.mono hsub)
  obtain ⟨hood, _, heq⟩ := hparam.2.2.2.2
  refine ⟨_, hnhds, patch.chart '' ballPiece, Subset.rfl, hpiece, (image_mono hsub).trans (heq ▸ inter_subset_left), ?_⟩
  intro sub hm hs
  have hcut := measurable_cut hbp hcp hm
  have him : patch.chart '' (patch.chart ⁻¹' sub ∩ ballPiece) = sub := by
    rw [image_preimage_inter, inter_eq_left.mpr hs]
  rw [← him]
  exact hcharts hparam _ hcut (inter_subset_right.trans hsub)

end Cartan.EmbeddedPatchWeightedHausdorff
