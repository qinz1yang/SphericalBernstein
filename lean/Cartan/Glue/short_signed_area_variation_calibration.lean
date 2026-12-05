import Cartan.Spec.short_signed_area_variation_calibration
import Cartan.Spec.positive_regular_meridian_area_formula
import Cartan.Spec.physical_short_displaced_meridian_regular
import Cartan.Spec.physical_displaced_density_integrable_on_chamber
import Cartan.Spec.physical_short_positive_orbit_identification
import Cartan.Spec.physical_short_graph_reflection_doubling
import Cartan.Spec.physical_open_tube_signed_line

namespace Cartan.Glue

open PhysicalDistanceHomotopy PhysicalSchauderVariation

theorem short_signed_area_variation_calibration :
    Cartan.Spec.positive_regular_meridian_area_formula →
    Cartan.Spec.physical_short_displaced_meridian_regular →
    Cartan.Spec.physical_displaced_density_integrable_on_chamber →
    Cartan.Spec.physical_short_positive_orbit_identification →
    Cartan.Spec.physical_short_graph_reflection_doubling →
    Cartan.Spec.physical_open_tube_signed_line →
    Cartan.Spec.short_signed_area_variation_calibration := by
  intro orbitArea regular integrable identify doubleMass line dim center normal dims tube bounds
  obtain ⟨orbitFactor, orbitPos, orbitLaw⟩ := orbitArea dim dims
  let scale : ℝ := PatchHausdorffArea.normalization (dim + 4)
  have scalePos : 0 < scale := by
    exact_mod_cast PatchHausdorffArea.normalization_pos (dim + 4)
  have calPos : 0 < PhysicalChamberForms.calibration dim := by
    unfold PhysicalChamberForms.calibration
    split <;> positivity
  let factor := PhysicalChamberForms.calibration dim * scale / (2 * orbitFactor)
  refine ⟨factor, div_pos (mul_pos calPos scalePos) (mul_pos (by norm_num) orbitPos), ?_⟩
  intro height signedHeight short test signedTest
  let full := fun step : ℝ => (Cartan.area (Round.graph (PhysicalSignedTube.surface dim center)
    normal (height + step • test))).toReal / scale
  have same : Filter.EventuallyEq (nhds (0 : ℝ))
      (fun step : ℝ => graphArea dim center (height + step • test)) (fun step => factor * full step) := by
    filter_upwards [line dim center normal tube height test signedHeight short signedTest] with step good
    let moved := height + step • test
    obtain ⟨positiveGraph, disjoint⟩ := identify dim center normal dims tube moved good.1 good.2
    have halfArea := orbitLaw (displacedSection dim center moved)
      (regular dim center normal dims tube bounds moved good.1 good.2) disjoint
      (integrable dim center normal dims tube bounds moved good.1.regular)
    change graphArea dim center moved = factor *
      ((Cartan.area (Round.graph (PhysicalSignedTube.surface dim center) normal moved)).toReal / scale)
    rw [doubleMass dim center normal dims tube moved good.1 good.2, ENNReal.toReal_mul,
      positiveGraph, halfArea]
    simp only [ENNReal.toReal_ofNat, graphArea, factor]
    field_simp [orbitPos.ne', scalePos.ne'] <;> ring
  exact same.deriv_eq.trans (deriv_const_mul_field factor)

end Cartan.Glue
