import Cartan.Lib.PhysicalGraphChamberProfile
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalAreaChamberMeasure
import Cartan.Lib.FoldedEndpointOrbits

noncomputable section

open Set Metric

namespace Cartan.MeridianPositiveWeightProfile

open FoldedEndpointOrbits PhysicalGraphChamberProfile PhysicalChamberForms
open PhysicalSectionRealization PhysicalAreaChamberMeasure

variable {dim : ℕ} [NeZero dim] {meridian : Field (Vec 4)}
  {weight : Vec (dim + 6) → ℝ} {profile : Field ℝ}

theorem orbit_value (reads : HasProfile dim meridian weight profile) (site : Site)
    {point : Sphere (dim + 5)} (orbit : point ∈ Folded.meridianOrbit dim (meridian site.val.1 site.val.2)) :
    weight point.val = restrictField profile site := by
  apply reads _ _ site.property
  obtain ⟨axis, unit, rotation, moved⟩ := orbit
  obtain ⟨orthogonal, sends⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis
    ((sectionAxis_unit dim).trans unit.symm)
  refine ⟨rotation, orthogonal, Or.inl ?_⟩
  rw [← meridian_eq_section, FoldedOrbitSymmetries.act_meridian, sends, moved]

theorem profile_regular (reg : RegularMeridian meridian)
    (reads : HasProfile dim meridian weight profile)
    (continuous : ContinuousOn weight (Round.inSpace (positiveSamples dim meridian)))
    (bounded : ∃ upper : ℝ, ∀ point ∈ Round.inSpace (positiveSamples dim meridian), ‖weight point‖ ≤ upper) :
    Continuous (restrictField profile) ∧ ∃ upper : ℝ, ∀ site : Site, ‖restrictField profile site‖ ≤ upper := by
  let place := PhysicalGraphPlacement.meridian (sectionAxis dim) (sectionAxis_unit dim)
  let sectionAt := fun site : Site => place (meridian site.val.1 site.val.2)
  have sectionCont : Continuous sectionAt := by
    apply place.continuous.comp
    have regular : ContinuousOn (Function.uncurry meridian) chamber :=
      fun site member => (reg site.1 site.2 member).1.continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mp regular
  have inside (site : Site) : sectionAt site ∈ Round.inSpace (positiveSamples dim meridian) := by
    let point : Sphere (dim + 5) := ⟨sectionAt site, mem_sphere_zero_iff_norm.mpr
      ((place.norm_map _).trans (reg _ _ site.property).2.1)⟩
    exact ⟨point, ⟨site.val.1, site.val.2, site.property, sectionAxis dim, sectionAxis_unit dim, 1,
      (action_identity _).symm⟩, rfl⟩
  have value (site : Site) : weight (sectionAt site) = restrictField profile site := by
    apply reads _ _ site.property
    refine ⟨1, 1, Or.inl ?_⟩
    rw [action_identity]
    exact meridian_eq_section _ _
  constructor
  · rw [show restrictField profile = weight ∘ sectionAt from funext fun site => (value site).symm]
    exact continuous.comp_continuous sectionCont inside
  · obtain ⟨upper, bound⟩ := bounded
    exact ⟨upper, fun site => (value site) ▸ bound _ (inside site)⟩

end Cartan.MeridianPositiveWeightProfile
