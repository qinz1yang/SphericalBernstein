import Cartan.Spec.positive_regular_meridian_area_formula
import Cartan.Spec.meridian_axial_angle_cube
import Cartan.Spec.meridian_spectral_flag_angle_cube
import Cartan.Spec.meridian_angle_cube_presentation
import Cartan.Spec.meridian_angle_block_jacobian
import Cartan.Spec.meridian_angular_reference_mass
import Cartan.Spec.separated_chamber_cube_hausdorff

namespace Cartan.Glue

open MeridianAngularCube

theorem positive_regular_meridian_area_formula :
    Cartan.Spec.meridian_axial_angle_cube → Cartan.Spec.meridian_spectral_flag_angle_cube →
    Cartan.Spec.meridian_angle_cube_presentation → Cartan.Spec.meridian_angle_block_jacobian →
    Cartan.Spec.meridian_angular_reference_mass → Cartan.Spec.separated_chamber_cube_hausdorff →
    Cartan.Spec.positive_regular_meridian_area_formula := by
  intro axes flags presentation jacobian reference integrate axialDim allowed
  obtain ⟨dim, permitted, rfl⟩ : ∃ dim : ℕ, (dim = 3 ∨ dim = 5) ∧ axialDim = dim + 1 := by
    rcases allowed with rfl | rfl
    · exact ⟨3, Or.inl rfl, rfl⟩
    · exact ⟨5, Or.inr rfl, rfl⟩
  obtain ⟨axis⟩ := axes dim permitted
  obtain ⟨flag⟩ := flags
  obtain ⟨continuousWeight, positiveFactor⟩ := reference dim axis flag
  refine ⟨factor dim (referenceWeight axis flag), positiveFactor, ?_⟩
  intro sectionMap regular disjoint finiteDensity
  obtain ⟨covers, injective⟩ := presentation dim axis flag sectionMap regular
  obtain ⟨smooth, differential⟩ := jacobian dim axis flag sectionMap regular
  let density : Field ℝ := fun beta label => (physicalGeometry (dim + 1) sectionMap beta label).density
  have mass := integrate dim ((dim + 1) + 6) (chart axis flag sectionMap) density
    (referenceWeight axis flag) smooth (injective disjoint) differential continuousWeight finiteDensity
  have inclusion : Isometry (Subtype.val : Sphere ((dim + 1) + 5) → Vec ((dim + 1) + 6)) :=
    isometry_subtype_coe
  have imageMass := inclusion.hausdorffMeasure_image (d := ((dim + 5 : ℕ) : ℝ))
    (Or.inl (by positivity)) (FoldedEndpointOrbits.positiveSamples (dim + 1) sectionMap)
  rw [covers] at imageMass
  unfold area
  rw [show ((dim + 1 : ℕ) : ℝ) + 4 = ((dim + 5 : ℕ) : ℝ) by push_cast; ring, ← imageMass]
  exact mass

end Cartan.Glue
