import Cartan.Lib.MeridianAngularMass

noncomputable section

open Set MeasureTheory Function Filter Topology Metric
open scoped ContDiff ENNReal

namespace Cartan.MeridianWeightedChamberSlices

open Round PatchHausdorffArea EmbeddedPatchWeightedHausdorff MeridianProductChartMass

theorem local_product_mass_on {dim model amb : ℕ} {surface : Set (Vec model)}
    {sweep : (ℝ × ℝ) × Vec model → Vec amb} {density : (ℝ × ℝ) → ℝ}
    {sites : Set (ℝ × ℝ)} (sitesMeas : MeasurableSet sites) (hinj : InjOn sweep (sites ×ˢ surface)) (hint : IntegrableOn density sites)
    {chart : Vec dim → Vec model} {domain piece : Set (Vec dim)} (param : ParametrizesOn surface chart domain)
    (hp : MeasurableSet piece) (sub : piece ⊆ domain)
    (diff : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ sites →
      DifferentiableAt ℝ (chartOf sweep chart) pos)
    (law : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ sites →
      (fderiv ℝ (chartOf sweep chart) pos).normDet =
        (fderiv ℝ chart (productCoordinates dim pos).1).normDet * density (productCoordinates dim pos).2)
    (positive : ∀ site ∈ sites, 0 < density site) :
    μH[((dim + 2 : ℕ) : ℝ)] (sweep '' (sites ×ˢ (chart '' piece))) =
      ((normalization (dim + 2) : ℝ≥0∞) / normalization dim *
        (∫⁻ site in sites, ENNReal.ofReal (density site))) * μH[(dim : ℝ)] (chart '' piece) := by
  let coords := productCoordinates dim
  let productSet := coords ⁻¹' (piece ×ˢ sites)
  have pieceMeas : MeasurableSet productSet := (hp.prod sitesMeas).preimage coords.continuous.measurable
  have inside : chart '' piece ⊆ surface := by
    obtain ⟨hood, _, eqn⟩ := param.2.2.2.2
    exact (image_mono sub).trans (eqn ▸ inter_subset_left)
  have im : chartOf sweep chart '' productSet = sweep '' (sites ×ˢ (chart '' piece)) := by
    ext value
    constructor
    · rintro ⟨pos, member, rfl⟩
      exact ⟨_, ⟨member.2, _, member.1, rfl⟩, rfl⟩
    · rintro ⟨⟨site, _⟩, ⟨hs, base, hb, rfl⟩, rfl⟩
      refine ⟨coords.symm (base, site), ?_, ?_⟩
      · change coords (coords.symm (base, site)) ∈ piece ×ˢ sites
        rw [coords.apply_symm_apply]; exact ⟨hb, hs⟩
      · change sweep ((coords (coords.symm _)).2, chart (coords (coords.symm _)).1) = _
        rw [coords.apply_symm_apply]
  have chartInj := injOn_iff_injective.mpr param.2.2.2.1.injective
  have inj : InjOn (chartOf sweep chart) productSet := by
    intro first hf second hs eqn
    have same := hinj (show ((coords first).2, chart (coords first).1) ∈ sites ×ˢ surface from
      ⟨hf.2, inside ⟨_, hf.1, rfl⟩⟩) (show ((coords second).2, chart (coords second).1) ∈ sites ×ˢ surface from
      ⟨hs.2, inside ⟨_, hs.1, rfl⟩⟩) eqn
    exact coords.injective (Prod.ext (chartInj (sub hf.1) (sub hs.1) (congrArg Prod.snd same)) (congrArg Prod.fst same))
  have rankAng (base) (hb : base ∈ piece) : 0 < (fderiv ℝ chart base).normDet := by
    apply lt_of_le_of_ne (fderiv ℝ chart base).normDet_nonneg
    intro zero
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp zero.symm) (LinearMap.ker_eq_bot.mpr (param.2.2.1 _ (sub hb)))
  have rank (pos) (hh : pos ∈ productSet) : Injective (fderiv ℝ (chartOf sweep chart) pos) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    have zero := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h
    exact (mul_pos (rankAng _ hh.1) (positive _ hh.2)).ne' ((law pos hh.1 hh.2).symm.trans zero)
  have angMeas : AEMeasurable (fun base => ENNReal.ofReal (fderiv ℝ chart base).normDet) (volume.restrict piece) := by
    refine ContinuousOn.aemeasurable ?_ hp
    intro base hb
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).continuousAt_fderiv (by simp)))).continuousWithinAt
  have hint' : AEMeasurable (fun site => ENNReal.ofReal (density site)) (volume.restrict sites) :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have prodEq : (∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ (chartOf sweep chart) pos).normDet) =
      (∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet) *
      ∫⁻ site in sites, ENNReal.ofReal (density site) := by
    trans ∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ chart (coords pos).1).normDet * ENNReal.ofReal (density (coords pos).2)
    · apply setLIntegral_congr_fun pieceMeas
      intro pos hh
      dsimp only
      rw [law pos hh.1 hh.2, ENNReal.ofReal_mul (fderiv ℝ chart _).normDet_nonneg]
    · rw [(product_preserves_volume dim).setLIntegral_comp_preimage_emb coords.toHomeomorph.measurableEmbedding
        (fun parts => ENNReal.ofReal (fderiv ℝ chart parts.1).normDet * ENNReal.ofReal (density parts.2)) (piece ×ˢ sites),
        Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul angMeas hint']
  rw [← im, normalized_chart_mass pieceMeas (fun pos hh => diff pos hh.1 hh.2) rank inj, prodEq,
    normalized_chart_mass hp (fun base hb => (param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).differentiableAt (by simp))
      (fun base hb => param.2.2.1 _ (sub hb)) (chartInj.mono sub)]
  have nz : (normalization dim : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (normalization_pos dim).ne'
  rw [div_eq_mul_inv]
  calc _ = (↑(normalization (dim + 2)) * ((↑(normalization dim) : ℝ≥0∞)⁻¹ * ↑(normalization dim))) *
        ((∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet) * ∫⁻ site in sites, ENNReal.ofReal (density site)) := by
          rw [ENNReal.inv_mul_cancel nz ENNReal.coe_ne_top, mul_one]
       _ = _ := by ac_rfl

theorem compact_product_on {dim model amb : ℕ} {surface : Set (Vec model)} {map : (ℝ × ℝ) × Vec model → Vec amb}
    {sites : Set (ℝ × ℝ)} (sitesMeas : MeasurableSet sites) (compact : IsCompact surface) (reg : Regular dim surface) (inj : InjOn map (sites ×ˢ surface))
    (cont : ContinuousOn map (sites ×ˢ surface)) (mass : ℝ≥0∞)
    (localLaw : ∀ {chart : Vec dim → Vec model} {domain}, ParametrizesOn surface chart domain →
      ∀ piece, MeasurableSet piece → piece ⊆ domain → μH[((dim + 2 : ℕ) : ℝ)] (map '' (sites ×ˢ (chart '' piece))) =
        mass * μH[(dim : ℝ)] (chart '' piece)) :
    μH[((dim + 2 : ℕ) : ℝ)] (map '' (sites ×ˢ surface)) = mass * μH[(dim : ℝ)] surface := by
  classical
  let good := fun region : Set (Vec model) => MeasurableSet region ∧ region ⊆ surface ∧
    ∀ part, MeasurableSet part → part ⊆ region → μH[((dim + 2 : ℕ) : ℝ)] (map '' (sites ×ˢ part)) = mass * μH[(dim : ℝ)] part
  suffices cover : ∃ region, surface ⊆ region ∧ good region by
    obtain ⟨_, sub, _, _, formula⟩ := cover
    exact formula _ compact.measurableSet sub
  apply compact.induction_on (p := fun part => ∃ region, part ⊆ region ∧ good region)
  · exact ⟨∅, Subset.rfl, MeasurableSet.empty, empty_subset _, fun _ _ hs => by simp [subset_empty_iff.mp hs]⟩
  · rintro _ _ sub ⟨region, inside, valid⟩; exact ⟨region, sub.trans inside, valid⟩
  · rintro _ _ ⟨left, cl, ml, sl, lawl⟩ ⟨right, cr, mr, sr, lawr⟩
    refine ⟨left ∪ right, union_subset_union cl cr, ml.union mr, union_subset sl sr, ?_⟩
    intro sub meas inside
    let first := sub ∩ left
    let second := sub \ left
    have lf : first ⊆ left := inter_subset_right
    have rt : second ⊆ right := fun _ hh => (inside hh.1).resolve_left hh.2
    have disj : Disjoint first second := disjoint_left.mpr fun _ hf hs => hs.2 hf.2
    have sets : sub = first ∪ second := (inter_union_sdiff sub left).symm
    have lm := prod_mono (Subset.rfl : sites ⊆ sites) (lf.trans sl)
    have rm := prod_mono (Subset.rfl : sites ⊆ sites) (rt.trans sr)
    have ds : Disjoint (sites ×ˢ first) (sites ×ˢ second) := disjoint_left.mpr (fun _ hf hs => disjoint_left.mp disj hf.2 hs.2)
    have rs := meas.diff ml
    have measurable := (sitesMeas.prod rs).image_of_continuousOn_injOn (cont.mono rm) (inj.mono rm)
    rw [sets, prod_union, image_union, measure_union (ds.image inj lm rm) measurable,
      lawl first (meas.inter ml) lf, lawr second rs rt, measure_union disj rs, mul_add]
  intro pt hpt
  obtain ⟨patch, atPatch⟩ := reg pt hpt
  obtain ⟨domain, center, radius, param, sub, hood⟩ := EquatorLatitudeArea.compact_chart_neighborhood atPatch
  let piece := closedBall center radius
  have hp : MeasurableSet piece := isClosed_closedBall.measurableSet
  have continuous := param.2.1.continuousOn.mono sub
  have pi := injOn_iff_injective.mpr param.2.2.2.1.injective
  have measurable := hp.image_of_continuousOn_injOn continuous (pi.mono sub)
  obtain ⟨zone, _, eqn⟩ := param.2.2.2.2
  refine ⟨_, hood, patch.chart '' piece, Subset.rfl, measurable, (image_mono sub).trans (eqn ▸ inter_subset_left), ?_⟩
  intro part hm hs
  have cut := EmbeddedPatchWeightedHausdorff.measurable_cut hp continuous hm
  have image : patch.chart '' (patch.chart ⁻¹' part ∩ piece) = part := by rw [image_preimage_inter, inter_eq_left.mpr hs]
  rw [← image]
  exact localLaw param _ cut (inter_subset_right.trans sub)

end Cartan.MeridianWeightedChamberSlices
