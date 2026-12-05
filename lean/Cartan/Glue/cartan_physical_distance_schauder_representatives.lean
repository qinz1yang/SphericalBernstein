import Cartan.Spec.cartan_physical_distance_schauder_representatives
import Cartan.Spec.physical_schauder_finite_graph_atlas
import Cartan.Spec.physical_schauder_chart_euler_equation
import Cartan.Spec.schauder_atlas_first_jet_restriction
import Cartan.Spec.physical_schauder_chart_linear_data
import Cartan.Spec.schauder_atlas_second_jet_extension
import Cartan.Spec.physical_distance_gated_solution_trace_congruence

namespace Cartan.Glue

theorem cartan_physical_distance_schauder_representatives :
    Cartan.Spec.physical_schauder_finite_graph_atlas →
    Cartan.Spec.physical_schauder_chart_euler_equation →
    Cartan.Spec.schauder_atlas_first_jet_restriction →
    Cartan.Spec.physical_schauder_chart_linear_data →
    Cartan.Spec.schauder_atlas_second_jet_extension →
    Cartan.Spec.physical_distance_gated_solution_trace_congruence →
    Cartan.Spec.cartan_physical_distance_schauder_representatives := by
  intro charts euler restrictFirst linearData extendSecond transport schauder
  intro dim center normal small tube chamber exponent bound positive atMostOne nonnegative
  obtain ⟨atlas⟩ := charts dim center normal tube
  obtain ⟨chartBound, chartNonneg, restrictHeight⟩ :=
    restrictFirst _ _ _ atlas exponent bound positive atMostOne nonnegative
  obtain ⟨lower, upper, dataBound, lowerPos, ordered, _, localData⟩ :=
    linearData dim center normal tube atlas exponent chartBound positive atMostOne chartNonneg
  obtain ⟨beta, innerBound, betaPos, betaLe, innerNonneg, interiorEstimate⟩ :=
    schauder (dim + 4) (by omega) 0 1 2 lower upper exponent dataBound
      (by norm_num) (by norm_num) lowerPos ordered positive atMostOne
  obtain ⟨cap, capNonneg, extendHeight⟩ :=
    extendSecond _ _ _ atlas beta innerBound betaPos betaLe innerNonneg
  refine ⟨beta, cap, betaPos, betaLe, capNonneg, ?_⟩
  rintro time height solved gated ⟨first, same, firstBound⟩
  have restricted := restrictHeight height first same firstBound
  obtain ⟨agrees, globalBound⟩ := extendHeight height (fun index => by
    have chartLaw := euler dim center normal small tube chamber (atlas.patch index) time height solved gated
    obtain ⟨rhs, equation, values, coeffBound, rhsBound⟩ :=
      localData index time height solved.1.regular gated.1 (restricted index) chartLaw
    exact interiorEstimate _ rhs _ equation values coeffBound rhsBound)
  obtain ⟨stillSolves, stillGated⟩ := transport dim center normal (by omega) tube (time : ℝ)
    (1 / 2000) height (atlas.extend height) solved gated agrees (contDiffOn_univ.mp globalBound.regular)
  exact ⟨atlas.extend height, agrees, stillSolves, stillGated, globalBound⟩

end Cartan.Glue
