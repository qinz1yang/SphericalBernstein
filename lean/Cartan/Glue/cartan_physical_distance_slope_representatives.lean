import Cartan.Spec.cartan_physical_distance_slope_representatives
import Cartan.Spec.physical_slope_ball_atlas
import Cartan.Spec.physical_slope_chart_gate
import Cartan.Spec.physical_slope_chart_variation
import Cartan.Spec.tube_gram_flux_compact_ellipticity
import Cartan.Spec.bounded_jet_ball_gradient_holder
import Cartan.Spec.finite_ball_chart_holder_extension

namespace Cartan.Glue

theorem cartan_physical_distance_slope_representatives :
    Cartan.Spec.physical_slope_ball_atlas →
    Cartan.Spec.physical_slope_chart_gate →
    Cartan.Spec.physical_slope_chart_variation →
    Cartan.Spec.tube_gram_flux_compact_ellipticity →
    Cartan.Spec.bounded_jet_ball_gradient_holder →
    Cartan.Spec.finite_ball_chart_holder_extension →
    Cartan.Spec.cartan_physical_distance_slope_representatives := by
  intro atlas gateEstimate variation ellipticity interiorEstimate extend
  intro dim center normal dimension tube chamber
  obtain ⟨compact, count, charts, rays, cover⟩ := atlas dim center normal tube
  obtain ⟨slopeBound, slopeNonneg, traceBox⟩ :=
    gateEstimate dim center normal dimension tube chamber count charts rays
  obtain ⟨lower, cap, lowerPos, capNonneg, coefficients⟩ :=
    ellipticity (dim + 4) (dim + 6) count (fun index => (charts index).param)
      (fun index => normal ∘ (charts index).param) (fun index => (charts index).paramRegular)
      rays (1 / 320000) slopeBound (by norm_num) (by norm_num) slopeNonneg
  obtain ⟨exponent, constant, exponentPos, exponentLe, constantNonneg, estimate⟩ :=
    interiorEstimate (dim + 4) (by omega) (1 / 320000) slopeBound lower cap
      (by norm_num) slopeNonneg lowerPos capNonneg
  obtain ⟨bound, boundNonneg, representative⟩ :=
    extend (dim + 4) (dim + 6) count _ charts compact cover
      exponent constant exponentPos exponentLe constantNonneg
  refine ⟨exponent, bound, exponentPos, exponentLe, boundNonneg, ?_⟩
  intro time height solves gated
  apply representative height
  intro index
  obtain ⟨regular, inBox⟩ := traceBox height solves.1 gated index
  exact estimate _ _ _ (coefficients index time) regular inBox
    (variation dim center normal dimension tube chamber (charts index) (rays index) time height solves gated)

end Cartan.Glue
