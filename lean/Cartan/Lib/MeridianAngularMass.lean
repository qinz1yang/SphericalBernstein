import Cartan.Lib.MeridianAngularSampling
import Cartan.Lib.MeridianProductChartMass

noncomputable section

open Set Metric Filter Topology MeasureTheory Function
open scoped ENNReal ContDiff

namespace Cartan.MeridianAngularMass

open MeridianAngularFiber MeridianAngularSampling MeridianProductChartMass PhysicalChamberForms
open Round FoldedEndpointOrbits PatchHausdorffArea

theorem compact_product_gluing {dim model amb : ℕ} {surface : Set (Vec model)} {map : (ℝ × ℝ) × Vec model → Vec amb}
    (compact : IsCompact surface) (reg : Regular dim surface) (inj : InjOn map (chamber ×ˢ surface))
    (cont : ContinuousOn map (chamber ×ˢ surface)) (mass : ℝ≥0∞)
    (localLaw : ∀ {chart : Vec dim → Vec model} {domain}, ParametrizesOn surface chart domain →
      ∀ piece, MeasurableSet piece → piece ⊆ domain → μH[((dim + 2 : ℕ) : ℝ)] (map '' (chamber ×ˢ (chart '' piece))) =
        mass * μH[(dim : ℝ)] (chart '' piece)) :
    μH[((dim + 2 : ℕ) : ℝ)] (map '' (chamber ×ˢ surface)) = mass * μH[(dim : ℝ)] surface := by
  classical
  let good := fun region : Set (Vec model) => MeasurableSet region ∧ region ⊆ surface ∧
    ∀ part, MeasurableSet part → part ⊆ region → μH[((dim + 2 : ℕ) : ℝ)] (map '' (chamber ×ˢ part)) = mass * μH[(dim : ℝ)] part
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
    have lm := prod_mono (Subset.rfl : chamber ⊆ chamber) (lf.trans sl)
    have rm := prod_mono (Subset.rfl : chamber ⊆ chamber) (rt.trans sr)
    have ds : Disjoint (chamber ×ˢ first) (chamber ×ˢ second) := disjoint_left.mpr (fun _ hf hs => disjoint_left.mp disj hf.2 hs.2)
    have rs := meas.diff ml
    have measurable := (PhysicalAreaChamberMeasure.chamber_measurable.prod rs).image_of_continuousOn_injOn (cont.mono rm) (inj.mono rm)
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

theorem angular_mass_pos (dim : ℕ) (nonzero : 0 < dim) : 0 < μH[((dim + 2 : ℕ) : ℝ)] (angles dim) := by
  let axis : Vec dim := EuclideanSpace.single ⟨0, nonzero⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis]
  obtain ⟨patch, _, domain, hb, param⟩ := angles_regular dim _ (angleOf_mem unit 1)
  have pi := injOn_iff_injective.mpr param.2.2.2.1.injective
  obtain ⟨zone, _, im⟩ := param.2.2.2.2
  apply lt_of_lt_of_le (b := μH[((dim + 2 : ℕ) : ℝ)] (patch.chart '' domain)) _ (measure_mono (im ▸ inter_subset_left))
  rw [normalized_chart_mass param.1.measurableSet (fun pos h => (param.2.1.contDiffAt (param.1.mem_nhds h)).differentiableAt (by simp)) param.2.2.1 pi]
  apply pos_iff_ne_zero.mpr
  apply mul_ne_zero (ENNReal.coe_ne_zero.mpr (normalization_pos _).ne')
  rw [Ne, lintegral_eq_zero_iff' _]
  · intro zero
    have almost := (ae_restrict_iff' param.1.measurableSet).mp zero
    have null : ∀ᵐ pos ∂(volume : Measure (Vec (dim+2))), pos ∉ domain := by
      filter_upwards [almost] with pos value hh
      have ne := (LinearMap.normDet_eq_zero_iff_ker_ne_bot.not.mpr (not_not_intro (LinearMap.ker_eq_bot.mpr (param.2.2.1 pos hh))))
      exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (fderiv ℝ patch.chart pos).normDet_nonneg (Ne.symm ne))).ne' (value hh)
    exact (param.1.measure_pos volume ⟨patch.base, hb⟩).ne' (by simpa using ae_iff.mp null)
  · apply ContinuousOn.aemeasurable _ param.1.measurableSet
    intro pos h
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((param.2.1.contDiffAt (param.1.mem_nhds h)).continuousAt_fderiv (by simp)))).continuousWithinAt

def factor (dim : ℕ) : ℝ := (normalization (dim + 4) : ℝ) / normalization (dim + 2) *
  (μH[((dim + 2 : ℕ) : ℝ)] (angles dim)).toReal

theorem factor_pos (dim : ℕ) (nonzero : 0 < dim) : 0 < factor dim := by
  apply mul_pos (div_pos (normalization_pos _) (normalization_pos _))
  exact ENNReal.toReal_pos (angular_mass_pos dim nonzero).ne' (EquatorLatitudeArea.finite_regular_compact_mass (angles_compact dim) (angles_regular dim)).ne

theorem density_positive {dim : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field) {site : ℝ × ℝ} (hs : site ∈ chamber) :
    0 < (physicalGeometry dim field site.1 site.2).density := by
  obtain ⟨_, _, independent, axial, gaps⟩ := reg _ _ hs
  exact mul_pos (mul_pos (Real.sqrt_pos_of_pos (Matrix.posDef_gram_of_linearIndependent independent).det_pos)
    (Finset.prod_pos (fun index _ => gaps index))) (pow_pos axial _)

theorem area_of_chart_jacobian {dim : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (field site.1 site.2)))
    (hint : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry dim field site.1 site.2).density) chamber)
    (law : ∀ {chart : Vec (dim + 2) → Vec (dim + 5)} {domain}, ParametrizesOn (angles dim) chart domain →
      ∀ pos, (productCoordinates (dim + 2) pos).1 ∈ domain → (productCoordinates (dim + 2) pos).2 ∈ chamber →
      (fderiv ℝ (chartOf (sweep dim field) chart) pos).normDet =
        (fderiv ℝ chart (productCoordinates (dim + 2) pos).1).normDet *
        (physicalGeometry dim field (productCoordinates (dim + 2) pos).2.1 (productCoordinates (dim + 2) pos).2.2).density) :
    (area (positiveSamples dim field)).toReal = factor dim * chamberIntegral (fun beta label => (physicalGeometry dim field beta label).density) := by
  let density := fun site : ℝ × ℝ => (physicalGeometry dim field site.1 site.2).density
  let mass := (normalization (dim + 4) : ℝ≥0∞) / normalization (dim + 2) * ∫⁻ site in chamber, ENNReal.ofReal (density site)
  have continuous : ContinuousOn (sweep dim field) (chamber ×ˢ angles dim) := fun input hi =>
    (sweep_smooth reg input.1 hi.1 input.2).continuousAt.continuousWithinAt
  have combined := compact_product_gluing (angles_compact dim) (angles_regular dim) (sweep_injOn reg distinct) continuous mass (by
    intro chart domain param piece hp hs
    apply local_product_mass (sweep_injOn reg distinct) hint param hp hs _ (fun pos hb hi => law param pos (hs hb) hi)
      (fun _ h => density_positive reg h)
    intro pos hb hi
    let coords := productCoordinates (dim + 2)
    have chartDiff := (param.2.1.contDiffAt (param.1.mem_nhds (hs hb))).differentiableAt (by simp)
    change DifferentiableAt ℝ (sweep dim field ∘ fun value => ((coords value).2, chart (coords value).1)) pos
    have outer := (sweep_smooth reg (coords pos).2 hi (chart (coords pos).1)).differentiableAt (by simp)
    exact outer.comp pos ((differentiableAt_snd.comp pos coords.differentiableAt).prodMk
      (chartDiff.comp pos (differentiableAt_fst.comp pos coords.differentiableAt))))
  rw [EquatorLatitudeArea.area_inSpace, ← sweep_image reg]
  change (μH[(dim : ℝ) + 4] (sweep dim field '' (chamber ×ˢ angles dim))).toReal = _
  rw [show (dim : ℝ) + 4 = ((dim + 2 + 2 : ℕ) : ℝ) by push_cast; ring, combined]
  have nonneg : 0 ≤ᵐ[volume.restrict chamber] density := (ae_restrict_iff' PhysicalAreaChamberMeasure.chamber_measurable).mpr
    (ae_of_all _ fun _ h => (density_positive reg h).le)
  have chamberEq : (∫ site in chamber, density site) = chamberIntegral (fun beta label => (physicalGeometry dim field beta label).density) := by
    have eqn := PhysicalAreaChamberMeasure.chamberIntegral_eq (fun beta label => (physicalGeometry dim field beta label).density)
      ((integrableOn_iff_comap_subtypeVal PhysicalAreaChamberMeasure.chamber_measurable).mp hint)
    exact (integral_subtype_comap PhysicalAreaChamberMeasure.chamber_measurable density).symm.trans eqn.symm
  simp only [mass, factor, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal,
    ← integral_eq_lintegral_of_nonneg_ae nonneg hint.aestronglyMeasurable, chamberEq]
  ring

end Cartan.MeridianAngularMass
