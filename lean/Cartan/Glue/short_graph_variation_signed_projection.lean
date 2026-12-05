import Cartan.Spec.short_graph_variation_signed_projection
import Cartan.Spec.polar_character_probability_symmetry
import Cartan.Spec.polar_character_orbit_jet_integrable
import Cartan.Spec.polar_character_mean_jet
import Cartan.Spec.short_graph_first_area_jet_functional
import Cartan.Spec.short_graph_first_area_single_motion

namespace Cartan.Glue

open PhysicalCharacterTestJets

theorem short_graph_variation_signed_projection :
    Cartan.Spec.polar_character_probability_symmetry →
    Cartan.Spec.polar_character_orbit_jet_integrable →
    Cartan.Spec.polar_character_mean_jet →
    Cartan.Spec.short_graph_first_area_jet_functional →
    Cartan.Spec.short_graph_first_area_single_motion →
    Cartan.Spec.short_graph_variation_signed_projection := by
  intro symmetry integrability meanJet represent invariant dim center normal tube test regular
  obtain ⟨law, signedMean⟩ := symmetry dim
  have integrable := integrability dim law test regular
  obtain ⟨meanRegular, jet_eq⟩ := meanJet dim law test regular integrable
  obtain ⟨rotated, reflected⟩ := signedMean test regular.continuous
  refine ⟨mean law test, ⟨meanRegular, fun rotation orthogonal point _ =>
    rotated rotation orthogonal point, fun point _ => reflected point⟩, ?_⟩
  intro height signedHeight short
  obtain ⟨functional, value⟩ := represent dim center normal tube height signedHeight.regular short
  rw [value (mean law test) meanRegular, jet_eq]
  have commute := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := JetField dim)
    (Fₗ := ℝ) (μ := (law : MeasureTheory.Measure (Motion dim)))
    (φ := orbitJet test regular) functional integrable
  apply Eq.trans _ commute
  symm
  apply MeasureTheory.integral_eq_const
  exact Filter.Eventually.of_forall fun motion =>
    (value (twist motion test) (twist_regular motion regular)).symm.trans
      (invariant dim center normal tube height signedHeight test motion)

end Cartan.Glue
