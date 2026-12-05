import Cartan.Lib.MeridianAngularJacobian
import Cartan.Lib.MeridianAngularMass

noncomputable section

open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.MeridianEulerWeightedArea

open MeridianAngularFiber MeridianAngularSampling MeridianProductChartMass MeridianAngularMass
open Round FoldedEndpointOrbits PhysicalChamberForms PatchHausdorffArea

private theorem angular_gluing {dim model amb : ℕ} {surface : Set (Vec model)}
    {plot : (ℝ × ℝ) × Vec model → Vec amb} (compact : IsCompact surface) (reg : Regular dim surface)
    (inj : InjOn plot (chamber ×ˢ surface)) (cont : ContinuousOn plot (chamber ×ˢ surface))
    (measure : Measure (Vec amb)) (factor : ℝ≥0∞)
    (localLaw : ∀ {chart : Vec dim → Vec model} {domain}, ParametrizesOn surface chart domain →
      ∀ piece, MeasurableSet piece → piece ⊆ domain → measure (plot '' (chamber ×ˢ (chart '' piece))) =
        factor * μH[(dim : ℝ)] (chart '' piece)) :
    measure (plot '' (chamber ×ˢ surface)) = factor * μH[(dim : ℝ)] surface := by
  classical
  let good := fun region : Set (Vec model) => MeasurableSet region ∧ region ⊆ surface ∧
    ∀ part, MeasurableSet part → part ⊆ region → measure (plot '' (chamber ×ˢ part)) = factor * μH[(dim : ℝ)] part
  suffices cover : ∃ region, surface ⊆ region ∧ good region by
    obtain ⟨_, sub, _, _, law⟩ := cover
    exact law _ compact.measurableSet sub
  apply compact.induction_on (p := fun part => ∃ region, part ⊆ region ∧ good region)
  · exact ⟨∅, Subset.rfl, MeasurableSet.empty, empty_subset _, fun _ _ sub => by simp [subset_empty_iff.mp sub]⟩
  · rintro _ _ sub ⟨region, inside, valid⟩
    exact ⟨region, sub.trans inside, valid⟩
  · rintro _ _ ⟨left, cl, ml, sl, lawl⟩ ⟨right, cr, mr, sr, lawr⟩
    refine ⟨left ∪ right, union_subset_union cl cr, ml.union mr, union_subset sl sr, ?_⟩
    intro part meas inside
    let first := part ∩ left
    let second := part \ left
    have lf : first ⊆ left := inter_subset_right
    have rt : second ⊆ right := fun _ hh => (inside hh.1).resolve_left hh.2
    have disj : Disjoint first second := disjoint_left.mpr (fun _ hf hs => hs.2 hf.2)
    have sets : part = first ∪ second := (inter_union_sdiff part left).symm
    have lm := prod_mono (Subset.rfl : chamber ⊆ chamber) (lf.trans sl)
    have rm := prod_mono (Subset.rfl : chamber ⊆ chamber) (rt.trans sr)
    have ds : Disjoint (chamber ×ˢ first) (chamber ×ˢ second) := disjoint_left.mpr (fun _ hf hs => disjoint_left.mp disj hf.2 hs.2)
    have rs := meas.diff ml
    have measurable := (PhysicalAreaChamberMeasure.chamber_measurable.prod rs).image_of_continuousOn_injOn (cont.mono rm) (inj.mono rm)
    rw [sets, prod_union, image_union, measure_union (ds.image inj lm rm) measurable,
      lawl first (meas.inter ml) lf, lawr second rs rt, measure_union disj rs, mul_add]
  intro pt hpt
  obtain ⟨patch, atPatch⟩ := reg pt hpt
  obtain ⟨domain, base, radius, param, sub, hood⟩ := EquatorLatitudeArea.compact_chart_neighborhood atPatch
  let piece := Metric.closedBall base radius
  have hp : MeasurableSet piece := Metric.isClosed_closedBall.measurableSet
  have continuous := param.2.1.continuousOn.mono sub
  have pi := injOn_iff_injective.mpr param.2.2.2.1.injective
  obtain ⟨zone, _, eqn⟩ := param.2.2.2.2
  refine ⟨_, hood, patch.chart '' piece, Subset.rfl, hp.image_of_continuousOn_injOn continuous (pi.mono sub),
    (image_mono sub).trans (eqn ▸ inter_subset_left), ?_⟩
  intro part hm hs
  have cut := EmbeddedPatchWeightedHausdorff.measurable_cut hp continuous hm
  have image : patch.chart '' (patch.chart ⁻¹' part ∩ piece) = part := by rw [image_preimage_inter, inter_eq_left.mpr hs]
  rw [← image]
  exact localLaw param _ cut (inter_subset_right.trans sub)

private theorem product_weight {dim model amb : ℕ} {surface : Set (Vec model)}
    {plot : (ℝ × ℝ) × Vec model → Vec amb} {chart : Vec dim → Vec model} {domain piece : Set (Vec dim)}
    {density : ℝ × ℝ → ℝ} {weight : Vec amb → ℝ≥0∞} {profile : ℝ × ℝ → ℝ≥0∞}
    (continuous : Continuous weight) (profileMeas : AEMeasurable profile (volume.restrict chamber))
    (agrees : ∀ site ∈ chamber, ∀ angle ∈ surface, weight (plot (site, angle)) = profile site)
    (inj : InjOn plot (chamber ×ˢ surface)) (hd : IntegrableOn density chamber)
    (param : ParametrizesOn surface chart domain) (hp : MeasurableSet piece) (sub : piece ⊆ domain)
    (smooth : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ chamber →
      ContDiffAt ℝ 1 (chartOf plot chart) pos)
    (law : ∀ pos, (productCoordinates dim pos).1 ∈ piece → (productCoordinates dim pos).2 ∈ chamber →
      (fderiv ℝ (chartOf plot chart) pos).normDet =
        (fderiv ℝ chart (productCoordinates dim pos).1).normDet * density (productCoordinates dim pos).2)
    (positive : ∀ site ∈ chamber, 0 < density site) :
    ((μH[((dim + 2 : ℕ) : ℝ)] : Measure (Vec amb)).withDensity weight) (plot '' (chamber ×ˢ (chart '' piece))) =
      ((normalization (dim + 2) : ℝ≥0∞) / normalization dim *
        (∫⁻ site in chamber, ENNReal.ofReal (density site) * profile site)) * μH[(dim : ℝ)] (chart '' piece) := by
  let coords := productCoordinates dim
  let productSet := coords ⁻¹' (piece ×ˢ chamber)
  have measurable : MeasurableSet productSet := (hp.prod PhysicalAreaChamberMeasure.chamber_measurable).preimage coords.continuous.measurable
  have inside : chart '' piece ⊆ surface := by
    obtain ⟨_, _, eqn⟩ := param.2.2.2.2
    exact (image_mono sub).trans (eqn ▸ inter_subset_left)
  have image : chartOf plot chart '' productSet = plot '' (chamber ×ˢ (chart '' piece)) := by
    ext value
    constructor
    · rintro ⟨pos, member, rfl⟩
      exact ⟨_, ⟨member.2, _, member.1, rfl⟩, rfl⟩
    · rintro ⟨⟨site, _⟩, ⟨hs, base, hb, rfl⟩, rfl⟩
      refine ⟨coords.symm (base, site), ?_, ?_⟩
      · change coords (coords.symm (base, site)) ∈ piece ×ˢ chamber
        rw [coords.apply_symm_apply]; exact ⟨hb, hs⟩
      · change plot ((coords (coords.symm _)).2, chart (coords (coords.symm _)).1) = _
        rw [coords.apply_symm_apply]
  have chartInj := injOn_iff_injective.mpr param.2.2.2.1.injective
  have combinedInj : InjOn (chartOf plot chart) productSet := by
    intro first hf second hs eqn
    have same := inj (show ((coords first).2, chart (coords first).1) ∈ chamber ×ˢ surface from
      ⟨hf.2, inside ⟨_, hf.1, rfl⟩⟩) (show ((coords second).2, chart (coords second).1) ∈ chamber ×ˢ surface from
      ⟨hs.2, inside ⟨_, hs.1, rfl⟩⟩) eqn
    exact coords.injective (Prod.ext (chartInj (sub hf.1) (sub hs.1) (congrArg Prod.snd same)) (congrArg Prod.fst same))
  have chartRank (base) (hb : base ∈ piece) : 0 < (fderiv ℝ chart base).normDet := by
    apply lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    intro zero
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp zero.symm) (LinearMap.ker_eq_bot.mpr (param.2.2.1 _ (sub hb)))
  have rank (pos) (hh : pos ∈ productSet) : Injective (fderiv ℝ (chartOf plot chart) pos) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    exact (mul_pos (chartRank _ hh.1) (positive _ hh.2)).ne' ((law pos hh.1 hh.2).symm.trans (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h))
  have angularMeas : AEMeasurable (fun base => ENNReal.ofReal (fderiv ℝ chart base).normDet) (volume.restrict piece) := by
    refine ContinuousOn.aemeasurable ?_ hp
    intro base hb
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).continuousAt_fderiv (by simp)))).continuousWithinAt
  have siteMeas := hd.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mul profileMeas
  have separates : (∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ (chartOf plot chart) pos).normDet * weight (chartOf plot chart pos)) =
      (∫⁻ base in piece, ENNReal.ofReal (fderiv ℝ chart base).normDet) *
        ∫⁻ site in chamber, ENNReal.ofReal (density site) * profile site := by
    trans ∫⁻ pos in productSet, ENNReal.ofReal (fderiv ℝ chart (coords pos).1).normDet *
      (ENNReal.ofReal (density (coords pos).2) * profile (coords pos).2)
    · apply setLIntegral_congr_fun measurable
      intro pos member
      dsimp only
      rw [law pos member.1 member.2, ENNReal.ofReal_mul (fderiv ℝ chart _).normDet_nonneg,
        show weight (chartOf plot chart pos) = _ from agrees _ member.2 _ (inside ⟨_, member.1, rfl⟩), mul_assoc]
    · rw [(product_preserves_volume dim).setLIntegral_comp_preimage_emb coords.toHomeomorph.measurableEmbedding
        (fun parts => ENNReal.ofReal (fderiv ℝ chart parts.1).normDet * (ENNReal.ofReal (density parts.2) * profile parts.2))
        (piece ×ˢ chamber), Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact lintegral_prod_mul angularMeas siteMeas
  have combinedCont : ContinuousOn (chartOf plot chart) productSet := fun pos hp =>
    (smooth pos hp.1 hp.2).continuousAt.continuousWithinAt
  rw [← image, withDensity_apply _ (measurable.image_of_continuousOn_injOn combinedCont combinedInj),
    EmbeddedPatchWeightedHausdorff.weighted_chart measurable (fun pos hp => smooth pos hp.1 hp.2) rank combinedInj continuous.continuousOn,
    show (μH[((dim + 2 : ℕ) : ℝ)] : Measure (Vec (dim + 2))) = normalization (dim + 2) • volume from Measure.isAddLeftInvariant_eq_smul _ _,
    Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, separates,
    normalized_chart_mass hp (fun base hb => (param.2.1.contDiffAt (param.1.mem_nhds (sub hb))).differentiableAt (by simp))
      (fun base hb => param.2.2.1 _ (sub hb)) (chartInj.mono sub)]
  have nz : (normalization dim : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (normalization_pos dim).ne'
  rw [div_eq_mul_inv]
  conv_rhs => rw [show ∀ ang site : ℝ≥0∞, ∀ big : ℝ≥0∞,
    big * (↑(normalization dim) : ℝ≥0∞)⁻¹ * site * (↑(normalization dim) * ang) =
      big * (((↑(normalization dim) : ℝ≥0∞)⁻¹ * ↑(normalization dim)) * (ang * site)) from fun _ _ _ => by ac_rfl,
    ENNReal.inv_mul_cancel nz ENNReal.coe_ne_top, one_mul]

theorem positive_lintegral {count : ℕ} {meridian : Field (Vec 4)} (reg : RegularMeridian meridian)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit (count + 1) (meridian site.1 site.2)))
    (densityInt : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry (count+1) meridian site.1 site.2).density) chamber)
    {weight : Vec ((count+1)+6) → ℝ≥0∞} (continuous : Continuous weight) {profile : ℝ × ℝ → ℝ≥0∞}
    (profileMeas : AEMeasurable profile (volume.restrict chamber))
    (agrees : ∀ site ∈ chamber, ∀ angle ∈ angles (count+1), weight (sweep (count+1) meridian (site, angle)) = profile site) :
    (∫⁻ point in inSpace (positiveSamples (count+1) meridian), weight point ∂μH[(((count+1)+4 : ℕ) : ℝ)]) =
      ((normalization ((count+1)+4) : ℝ≥0∞) / normalization ((count+1)+2) *
        μH[(((count+1)+2 : ℕ) : ℝ)] (angles (count+1))) *
        ∫⁻ site in chamber, ENNReal.ofReal (physicalGeometry (count+1) meridian site.1 site.2).density * profile site := by
  let dim := count + 1
  let density := fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density
  let scale := (normalization (dim + 4) : ℝ≥0∞) / normalization (dim + 2) * ∫⁻ site in chamber, ENNReal.ofReal (density site) * profile site
  have cont : ContinuousOn (sweep dim meridian) (chamber ×ˢ angles dim) := fun input hi =>
    (sweep_smooth reg input.1 hi.1 input.2).continuousAt.continuousWithinAt
  have inj := sweep_injOn reg distinct
  have imageMeas := (PhysicalAreaChamberMeasure.chamber_measurable.prod (angles_compact dim).measurableSet).image_of_continuousOn_injOn cont inj
  have combined := angular_gluing (angles_compact dim) (angles_regular dim) inj cont
    ((μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim+6))).withDensity weight) scale (by
      intro chart domain param piece hp hs
      apply product_weight continuous profileMeas agrees inj densityInt param hp hs _
        (fun pos hb hi => MeridianAngularJacobian.chart_jacobian count reg param pos (hs hb) hi)
        (fun _ h => density_positive reg h)
      intro pos hb hi
      let coords := productCoordinates (dim + 2)
      have chartReg : ContDiffAt ℝ 1 chart (coords pos).1 :=
        (param.2.1.contDiffAt (param.1.mem_nhds (hs hb))).of_le (by simp)
      change ContDiffAt ℝ 1 (sweep dim meridian ∘ fun value => ((coords value).2, chart (coords value).1)) pos
      apply ((sweep_smooth reg (coords pos).2 hi (chart (coords pos).1)).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp pos
      exact (contDiffAt_snd.comp pos coords.contDiff.contDiffAt).prodMk (chartReg.comp pos (contDiffAt_fst.comp pos coords.contDiff.contDiffAt)))
  rw [withDensity_apply _ imageMeas, sweep_image reg] at combined
  rw [combined]
  dsimp only [scale, density, dim]
  ac_rfl

theorem positive_integral {dim : ℕ} (dimension : 0 < dim) {meridian : Field (Vec 4)}
    (reg : RegularMeridian meridian) (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ =>
      Folded.meridianOrbit dim (meridian site.1 site.2)))
    (densityInt : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density) chamber)
    {weight : Vec (dim+6) → ℝ} (continuous : Continuous weight) {profile : ℝ × ℝ → ℝ}
    (profileMeas : AEMeasurable profile (volume.restrict chamber))
    (agrees : ∀ site ∈ chamber, ∀ angle ∈ angles dim, weight (sweep dim meridian (site, angle)) = profile site)
    (weightInt : IntegrableOn weight (inSpace (positiveSamples dim meridian)) (μH[((dim+4 : ℕ) : ℝ)]))
    (rhsInt : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density * profile site) chamber) :
    (∫ point in inSpace (positiveSamples dim meridian), weight point ∂μH[((dim+4 : ℕ) : ℝ)]) =
      MeridianAngularMass.factor dim * ∫ site in chamber, (physicalGeometry dim meridian site.1 site.2).density * profile site := by
  cases dim with
  | zero => omega
  | succ count =>
    let dim := count + 1
    let density := fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density
    have convert (sign : ℝ) : (∫⁻ point in inSpace (positiveSamples dim meridian),
        ENNReal.ofReal (sign * weight point) ∂μH[((dim+4 : ℕ) : ℝ)]).toReal =
        MeridianAngularMass.factor dim * (∫⁻ site in chamber, ENNReal.ofReal (sign * (density site * profile site))).toReal := by
      have law := positive_lintegral reg distinct densityInt
        (weight := fun point => ENNReal.ofReal (sign * weight point))
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous))
        (profile := fun site => ENNReal.ofReal (sign * profile site))
        (aemeasurable_const.mul profileMeas).ennreal_ofReal (fun site hs angle ha => by rw [agrees site hs angle ha])
      have same : (∫⁻ site in chamber, ENNReal.ofReal (density site) * ENNReal.ofReal (sign * profile site)) =
          ∫⁻ site in chamber, ENNReal.ofReal (sign * (density site * profile site)) := by
        apply setLIntegral_congr_fun PhysicalAreaChamberMeasure.chamber_measurable
        intro site hs
        change ENNReal.ofReal (density site) * ENNReal.ofReal (sign * profile site) = _
        rw [← ENNReal.ofReal_mul (show 0 ≤ density site from (density_positive reg hs).le), mul_left_comm]
      rw [law, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div]
      simp only [ENNReal.coe_toReal, factor, dim, density] at same ⊢
      rw [same]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part weightInt,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part rhsInt, mul_sub]
    exact congrArg₂ (· - ·) (by simpa only [one_mul, dim, density] using convert 1)
      (by simpa only [neg_one_mul, dim, density] using convert (-1))

end Cartan.MeridianEulerWeightedArea
