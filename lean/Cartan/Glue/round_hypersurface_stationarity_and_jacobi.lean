import Cartan.Spec.round_hypersurface_stationarity_and_jacobi
import Cartan.Spec.round_compact_embedding_closed_range
import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Spec.round_stationarity_iff_weak_mean_zero
import Cartan.Spec.round_weak_mean_zero_iff_minimal
import Cartan.Spec.round_normal_area_eq_integrated_jacobian_near_zero
import Cartan.Spec.round_integrated_jacobian_first_and_second_variations

namespace Cartan.Glue

theorem round_hypersurface_stationarity_and_jacobi :
    Cartan.Spec.round_compact_embedding_closed_range →
    Cartan.Spec.round_patch_hausdorff_area_formula →
    Cartan.Spec.round_stationarity_iff_weak_mean_zero →
    Cartan.Spec.round_weak_mean_zero_iff_minimal →
    Cartan.Spec.round_normal_area_eq_integrated_jacobian_near_zero →
    Cartan.Spec.round_integrated_jacobian_first_and_second_variations →
    Cartan.Spec.round_hypersurface_stationarity_and_jacobi := by
  intro closedRange areaFormula ambient tests graphArea derivatives
  have criterion : Cartan.Round.StationarityCriterion := by
    intro dim surface closed
    exact (ambient areaFormula dim surface closed).trans (tests areaFormula dim surface closed)
  refine ⟨criterion, closedRange, ?_⟩
  intro dim surface closed normal speed unitNormal smoothSpeed
  have equalArea := graphArea areaFormula dim surface closed normal speed unitNormal smoothSpeed
  obtain ⟨first, second⟩ := derivatives areaFormula dim surface closed normal speed unitNormal smoothSpeed
  exact ⟨first.congr_of_eventuallyEq equalArea, fun stationary =>
    (second ((criterion dim surface closed).mp stationary)).congr_of_eventuallyEq equalArea.deriv⟩

end Cartan.Glue
