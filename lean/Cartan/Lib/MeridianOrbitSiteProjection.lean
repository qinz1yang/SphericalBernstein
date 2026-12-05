import Cartan.Lib.MeridianAngularSampling
import Cartan.Lib.MeridianProfileLocalization
import Cartan.Lib.PhysicalAreaChamberMeasure

noncomputable section

open MeasureTheory Set

namespace Cartan.MeridianOrbitSiteProjection

open FoldedEndpointOrbits PhysicalChamberForms PhysicalAreaChamberMeasure
open MeridianProfileLocalization MeridianAngularFiber MeridianAngularSampling

variable {dim : ℕ} {meridian : Field (Vec 4)}

theorem patch_chamber : orbitPatch dim meridian chamber = positiveSamples dim meridian := by
  ext point
  constructor
  · rintro ⟨site, member, orbit⟩
    exact ⟨site.1, site.2, member, orbit⟩
  · rintro ⟨beta, label, member, orbit⟩
    exact ⟨(beta, label), member, orbit⟩

theorem patch_measurable (reg : RegularMeridian meridian)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (meridian site.1 site.2)))
    {sites : Set (ℝ × ℝ)} (meas : MeasurableSet sites) (inside : sites ⊆ chamber) :
    MeasurableSet (orbitPatch dim meridian sites) := by
  have image : orbitPatch dim meridian sites = Subtype.val ⁻¹'
      (sweep dim meridian '' (sites ×ˢ angles dim)) := by
    ext point
    constructor
    · rintro ⟨site, member, orbit⟩
      have hit : point.val ∈ Subtype.val '' Folded.meridianOrbit dim (meridian site.1 site.2) :=
        ⟨point, orbit, rfl⟩
      rw [← orbit_image (reg _ _ (inside member)).2.1] at hit
      obtain ⟨angle, angular, value⟩ := hit
      exact ⟨(site, angle), ⟨member, angular⟩, value⟩
    · rintro ⟨⟨site, angle⟩, ⟨member, angular⟩, value⟩
      have hit : point.val ∈ sample (meridian site.1 site.2) '' angles dim := ⟨angle, angular, value⟩
      rw [orbit_image (reg _ _ (inside member)).2.1] at hit
      obtain ⟨other, orbit, eqn⟩ := hit
      exact ⟨site, member, Subtype.ext eqn ▸ orbit⟩
  rw [image]
  apply MeasurableSet.preimage _ measurable_subtype_coe
  apply (meas.prod (angles_compact dim).isClosed.measurableSet).image_of_continuousOn_injOn
  · exact fun pair member => (sweep_smooth reg pair.1 (inside member.1) pair.2).continuousAt.continuousWithinAt
  · exact (sweep_injOn reg distinct).mono (Set.prod_mono_left inside)

theorem exists_site (point : positiveSamples dim meridian) :
    ∃ site : Site, point.val ∈ Folded.meridianOrbit dim (meridian site.val.1 site.val.2) := by
  obtain ⟨beta, label, member, orbit⟩ := point.property
  exact ⟨⟨(beta, label), member⟩, orbit⟩

def siteOf (point : positiveSamples dim meridian) : Site := (exists_site point).choose

theorem mem_site_orbit (point : positiveSamples dim meridian) :
    point.val ∈ Folded.meridianOrbit dim (meridian (siteOf point).val.1 (siteOf point).val.2) :=
  (exists_site point).choose_spec

theorem image_preimage_site
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (meridian site.1 site.2)))
    (region : Set Site) :
    Subtype.val '' ((siteOf (dim := dim) (meridian := meridian)) ⁻¹' region) =
      orbitPatch dim meridian (Subtype.val '' region) := by
  ext point
  constructor
  · rintro ⟨source, member, rfl⟩
    exact ⟨(siteOf source).val, ⟨siteOf source, member, rfl⟩, mem_site_orbit source⟩
  · rintro ⟨_, ⟨site, member, rfl⟩, orbit⟩
    let source : positiveSamples dim meridian := ⟨point, site.val.1, site.val.2, site.property, orbit⟩
    have same : (siteOf source).val = site.val := distinct.elim_set (siteOf source).property
      site.property point (mem_site_orbit source) orbit
    refine ⟨source, ?_, rfl⟩
    change siteOf source ∈ region
    rwa [show siteOf source = site from Subtype.ext same]

theorem site_measurable (reg : RegularMeridian meridian)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (meridian site.1 site.2))) :
    Measurable (siteOf (dim := dim) (meridian := meridian)) := by
  intro region measurable
  have patch := patch_measurable reg distinct
    ((MeasurableEmbedding.subtype_coe chamber_measurable).measurableSet_image.mpr measurable)
    (show Subtype.val '' region ⊆ chamber by rintro _ ⟨site, _, rfl⟩; exact site.property)
  rw [← image_preimage_site distinct] at patch
  have posMeas := patch_chamber (dim := dim) (meridian := meridian) ▸
    patch_measurable reg distinct chamber_measurable Subset.rfl
  exact (MeasurableEmbedding.subtype_coe posMeas).measurableSet_image.mp patch

def halfMeasure (dim : ℕ) (meridian : Field (Vec 4)) : Measure (positiveSamples dim meridian) :=
  Measure.comap Subtype.val (Measure.hausdorffMeasure ((dim : ℝ) + 4))

theorem map_site_rect (reg : RegularMeridian meridian)
    (distinct : chamber.PairwiseDisjoint (fun site : ℝ × ℝ => Folded.meridianOrbit dim (meridian site.1 site.2)))
    {sites : Set (ℝ × ℝ)} (meas : MeasurableSet sites) (inside : sites ⊆ chamber) :
    (Measure.map siteOf (halfMeasure dim meridian)) (Subtype.val ⁻¹' sites) =
      area (orbitPatch dim meridian sites) := by
  have posMeas := patch_chamber (dim := dim) (meridian := meridian) ▸
    patch_measurable reg distinct chamber_measurable Subset.rfl
  rw [Measure.map_apply (site_measurable reg distinct) (meas.preimage measurable_subtype_coe),
    halfMeasure, comap_subtype_coe_apply posMeas, image_preimage_site distinct,
    Set.image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr inside]
  rfl

end Cartan.MeridianOrbitSiteProjection
