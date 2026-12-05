import Cartan.Spec.folded_center_first_variation_test_bound
import Cartan.Spec.folded_center_unit_test_trace_power
import Cartan.Spec.folded_chamber_trace_power_source_majorant
import Cartan.Spec.folded_dilated_center_trace_conversion
import Cartan.Spec.folded_compact_force_stripped_cofactor
import Cartan.Spec.folded_fitted_source_power_square_integral
import Cartan.Spec.folded_source_power_strict_ceiling_persistence

namespace Cartan.Glue

theorem folded_center_first_variation_test_bound :
    Cartan.Spec.folded_center_unit_test_trace_power →
    Cartan.Spec.folded_chamber_trace_power_source_majorant →
    Cartan.Spec.folded_dilated_center_trace_conversion →
    Cartan.Spec.folded_compact_force_stripped_cofactor →
    Cartan.Spec.folded_fitted_source_power_square_integral →
    Cartan.Spec.folded_source_power_strict_ceiling_persistence →
    Cartan.Spec.folded_center_first_variation_test_bound := by
  intro tested compare convertTrace strip square persist moving dim dimension
  dsimp only
  intro force tube _
  let bound : ℝ := 1 / 2 ^ 52
  have fitted := square convertTrace strip moving dim dimension tube
  have strict := fitted.trans_lt force.1
  have stable := persist moving dim dimension tube (bound ^ 2) strict
  have common := ((tested moving dim dimension tube).and (compare moving dim dimension tube)).and stable
  obtain ⟨cutoff, positive, atCutoff⟩ := common
  refine ⟨cutoff, positive, ?_⟩
  intro rows prescription ready test unit
  obtain ⟨⟨testBound, change⟩, ceiling⟩ := atCutoff rows prescription ready
  have squared := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg bound)).mp
    (((testBound test unit).trans change).trans ceiling)
  exact abs_le.mpr (abs_le_of_sq_le_sq' squared (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52))

end Cartan.Glue
