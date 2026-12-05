import Cartan.Lib.MeridianWeightedChamberSlices
import Cartan.Lib.MeridianAngularJacobian

noncomputable section

open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.PhysicalWeightedMeridianIntegral

open FoldedEndpointOrbits MeridianAngularSampling MeridianAngularFiber MeridianProductChartMass MeridianWeightedChamberSlices
open PhysicalChamberForms PatchHausdorffArea Round

def angularScale (dim : ℕ) : ℝ≥0∞ := (normalization (dim + 4) : ℝ≥0∞) / normalization (dim + 2) *
  μH[((dim + 2 : ℕ) : ℝ)] (angles dim)

theorem slice_mass {dim : ℕ} {sectionMap : Field (Vec 4)} (reg : RegularMeridian sectionMap)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit (dim + 1) (sectionMap site.1 site.2)))
    (hint : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry (dim + 1) sectionMap site.1 site.2).density) chamber)
    {sites : Set (ℝ × ℝ)} (meas : MeasurableSet sites) (sub : sites ⊆ chamber) :
    μH[(((dim + 1) + 4 : ℕ) : ℝ)] (sweep (dim + 1) sectionMap '' (sites ×ˢ angles (dim + 1))) =
      angularScale (dim + 1) * ∫⁻ site in sites, ENNReal.ofReal (physicalGeometry (dim + 1) sectionMap site.1 site.2).density := by
  let size := dim + 1
  let density := fun site : ℝ × ℝ => (physicalGeometry size sectionMap site.1 site.2).density
  let mass := (normalization (size + 4) : ℝ≥0∞) / normalization (size + 2) * ∫⁻ site in sites, ENNReal.ofReal (density site)
  have cover : sites ×ˢ angles size ⊆ chamber ×ˢ angles size := prod_mono sub Subset.rfl
  have inj := (sweep_injOn reg distinct).mono cover
  have continuous : ContinuousOn (sweep size sectionMap) (sites ×ˢ angles size) := fun input member =>
    (sweep_smooth reg input.1 (sub member.1) input.2).continuousAt.continuousWithinAt
  have combined := compact_product_on meas (angles_compact size) (angles_regular size) inj continuous mass (by
    intro chart domain param piece hp hs
    apply local_product_mass_on meas inj (hint.mono_set sub) param hp hs _
      (fun pos hb hi => MeridianAngularJacobian.chart_jacobian dim reg param pos (hs hb) (sub hi))
      (fun _ member => MeridianAngularMass.density_positive reg (sub member))
    intro pos hb hi
    let coords := productCoordinates (size + 2)
    have chartDiff := (param.2.1.contDiffAt (param.1.mem_nhds (hs hb))).differentiableAt (by simp)
    change DifferentiableAt ℝ (sweep size sectionMap ∘ fun value => ((coords value).2, chart (coords value).1)) pos
    exact ((sweep_smooth reg (coords pos).2 (sub hi) (chart (coords pos).1)).differentiableAt (by simp)).comp pos
      ((differentiableAt_snd.comp pos coords.differentiableAt).prodMk (chartDiff.comp pos (differentiableAt_fst.comp pos coords.differentiableAt))))
  exact combined.trans (by dsimp only [mass, angularScale, size, density]; ac_rfl)

theorem weighted_integral {dim : ℕ} {sectionMap : Field (Vec 4)} (reg : RegularMeridian sectionMap)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit (dim + 1) (sectionMap site.1 site.2)))
    (hint : IntegrableOn (fun site : ℝ × ℝ => (physicalGeometry (dim + 1) sectionMap site.1 site.2).density) chamber)
    {field : Vec ((dim + 1) + 6) → ℝ} {profile : ℝ × ℝ → ℝ}
    (fieldReg : ContinuousOn field (inSpace (positiveSamples (dim + 1) sectionMap))) (profileReg : ContinuousOn profile chamber)
    (constantOnOrbit : ∀ site ∈ chamber, ∀ angle ∈ angles (dim + 1), field (sweep (dim + 1) sectionMap (site, angle)) = profile site) :
    (∫ point in inSpace (positiveSamples (dim + 1) sectionMap), field point ∂μH[(((dim + 1) + 4 : ℕ) : ℝ)]) =
      MeridianAngularMass.factor (dim + 1) * ∫ site in chamber, (physicalGeometry (dim + 1) sectionMap site.1 site.2).density * profile site := by
  let size := dim + 1
  let image := inSpace (positiveSamples size sectionMap)
  let haus : Measure (Vec (size + 6)) := μH[((size + 4 : ℕ) : ℝ)]
  let weight := fun site : ℝ × ℝ => ENNReal.ofReal (physicalGeometry size sectionMap site.1 site.2).density
  let base := (volume.restrict chamber).withDensity weight
  have joint := sweep_image (dim := size) reg
  have chamberMeas := PhysicalAreaChamberMeasure.chamber_measurable
  have imageMeas : MeasurableSet image := by
    rw [show image = _ from joint.symm]
    exact (chamberMeas.prod (angles_compact size).measurableSet).image_of_continuousOn_injOn
      (fun point hp => (sweep_smooth reg point.1 hp.1 point.2).continuousAt.continuousWithinAt) (sweep_injOn reg distinct)
  have domainMeas : AEMeasurable profile (volume.restrict chamber) := profileReg.aemeasurable chamberMeas
  have baseMeas : AEMeasurable profile base := domainMeas.mono_ac (withDensity_absolutelyContinuous ..)
  have targetMeas : AEMeasurable field (haus.restrict image) := fieldReg.aemeasurable imageMeas
  have law : (haus.restrict image).map field = angularScale size • base.map profile := by
    ext target ht
    let sites := profile ⁻¹' target ∩ chamber
    have measurable : MeasurableSet sites := by
      classical
      let ext := chamber.piecewise profile 0
      have extMeas : Measurable ext := profileReg.measurable_piecewise continuousOn_const chamberMeas
      have eqn : sites = ext ⁻¹' target ∩ chamber := by
        ext site; by_cases member : site ∈ chamber <;> simp [sites, ext, member]
      exact eqn ▸ (extMeas ht).inter chamberMeas
    have pre : field ⁻¹' target ∩ image = sweep size sectionMap '' (sites ×ˢ angles size) := by
      ext point
      constructor
      · rintro ⟨value, member⟩
        obtain ⟨⟨site, angle⟩, ⟨hs, ha⟩, rfl⟩ := joint.symm.subset member
        change field (sweep (dim + 1) sectionMap (site, angle)) ∈ target at value
        rw [constantOnOrbit site hs angle ha] at value
        exact ⟨(site, angle), ⟨⟨value, hs⟩, ha⟩, rfl⟩
      · rintro ⟨⟨site, angle⟩, ⟨hs, ha⟩, rfl⟩
        refine ⟨?_, joint.subset (mem_image_of_mem _ (show (site, angle) ∈ chamber ×ˢ angles size from ⟨hs.2, ha⟩))⟩
        change field (sweep (dim + 1) sectionMap (site, angle)) ∈ target
        rw [constantOnOrbit site hs.2 angle ha]
        exact hs.1
    rw [Measure.map_apply_of_aemeasurable targetMeas ht, Measure.restrict_apply' imageMeas, pre,
      slice_mass reg distinct hint measurable inter_subset_right, Measure.smul_apply, Measure.map_apply_of_aemeasurable baseMeas ht]
    change _ = angularScale size * (volume.restrict chamber).withDensity weight (profile ⁻¹' target)
    have nullMeas := domainMeas.nullMeasurableSet_preimage ht
    rw [withDensity_apply₀ _ nullMeas, Measure.restrict_restrict₀ nullMeas]
  have sizeEq : (angularScale size).toReal = MeridianAngularMass.factor size := by
    simp only [angularScale, MeridianAngularMass.factor, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal]
  change (∫ point, field point ∂haus.restrict image) = _
  calc
    _ = ∫ value : ℝ, id value ∂(haus.restrict image).map field := (integral_map targetMeas measurable_id.aestronglyMeasurable).symm
    _ = (angularScale size).toReal * ∫ site, profile site ∂base := by
      rw [law, integral_smul_measure, integral_map baseMeas measurable_id.aestronglyMeasurable, smul_eq_mul]; rfl
    _ = _ := by
      rw [sizeEq]
      congr 1
      change (∫ site, profile site ∂(volume.restrict chamber).withDensity weight) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply setIntegral_congr_fun chamberMeas
      intro point member
      exact congrArg (· * profile point) (ENNReal.toReal_ofReal (MeridianAngularMass.density_positive (dim := size) reg member).le)

end Cartan.PhysicalWeightedMeridianIntegral
