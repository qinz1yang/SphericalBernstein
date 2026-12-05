import Cartan.Spec.physical_slope_chamber_area_rate
import Cartan.Spec.positive_regular_meridian_area_formula
import Cartan.Spec.physical_short_graph_reflection_doubling
import Cartan.Glue.short_signed_area_variation_calibration
import Cartan.Proof.physical_short_displaced_meridian_regular
import Cartan.Proof.physical_displaced_density_integrable_on_chamber
import Cartan.Proof.physical_short_positive_orbit_identification
import Cartan.Proof.physical_open_tube_signed_line

namespace Cartan.Glue

theorem physical_slope_chamber_area_rate :
    Cartan.Spec.positive_regular_meridian_area_formula →
    Cartan.Spec.physical_short_graph_reflection_doubling →
    Cartan.Spec.physical_slope_chamber_area_rate := by
  intro orbitArea doubling dim center normal dims tube bounds
  obtain ⟨factor, factorPos, comparison⟩ := short_signed_area_variation_calibration orbitArea
    Proof.physical_short_displaced_meridian_regular Proof.physical_displaced_density_integrable_on_chamber
    Proof.physical_short_positive_orbit_identification doubling Proof.physical_open_tube_signed_line
    dim center normal dims tube bounds
  have normalizationPos : 0 < (PatchHausdorffArea.normalization (dim + 4) : ℝ) := by
    exact_mod_cast PatchHausdorffArea.normalization_pos (dim + 4)
  refine ⟨factor / (PatchHausdorffArea.normalization (dim + 4) : ℝ), div_pos factorPos normalizationPos, ?_⟩
  intro height signedHeight short test signedTest
  rw [comparison height signedHeight short test signedTest, PhysicalSchauderVariation.fullFirstArea,
    deriv_div_const, PhysicalSlopeAreaTesting.areaRate]
  ring

end Cartan.Glue
