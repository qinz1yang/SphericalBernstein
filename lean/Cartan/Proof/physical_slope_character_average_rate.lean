import Cartan.Spec.physical_slope_character_average_rate
import Cartan.Proof.short_graph_variation_signed_projection

namespace Cartan.Proof

theorem physical_slope_character_average_rate : Cartan.Spec.physical_slope_character_average_rate := by
  intro dim center normal tube test testRegular
  obtain ⟨projected, projectedSigned, preserves⟩ :=
    short_graph_variation_signed_projection dim center normal tube test testRegular
  refine ⟨projected, projectedSigned, ?_⟩
  intro height signed short
  have same := preserves height signed short
  have positive : 0 < (PatchHausdorffArea.normalization (dim + 4) : ℝ) :=
    NNReal.coe_pos.mpr (PatchHausdorffArea.normalization_pos _)
  simpa only [PhysicalSchauderVariation.fullFirstArea, deriv_div_const,
    div_left_inj' positive.ne', PhysicalSlopeAreaTesting.areaRate] using same

end Cartan.Proof
