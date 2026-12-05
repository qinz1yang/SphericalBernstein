import Cartan.Spec.physical_distance_solution_holder_trace
import Cartan.Spec.physical_schauder_finite_graph_atlas
import Cartan.Spec.physical_schauder_chart_euler_equation
import Cartan.Spec.schauder_atlas_c2_first_jet_lipschitz
import Cartan.Spec.physical_schauder_chart_linear_data
import Cartan.Spec.lipschitz_nondivergence_hessian_one_eighth
import Cartan.Spec.schauder_atlas_second_jet_extension

open scoped BigOperators

namespace Cartan.Glue

theorem physical_distance_solution_holder_trace :
    Cartan.Spec.physical_schauder_finite_graph_atlas →
    Cartan.Spec.physical_schauder_chart_euler_equation →
    Cartan.Spec.schauder_atlas_c2_first_jet_lipschitz →
    Cartan.Spec.physical_schauder_chart_linear_data →
    Cartan.Spec.lipschitz_nondivergence_hessian_one_eighth →
    Cartan.Spec.schauder_atlas_second_jet_extension →
    Cartan.Spec.physical_distance_solution_holder_trace := by
  classical
  intro charts euler firstJets linearData interiorEstimate extendSecond
  intro dim center normal small tube chamber time height solved gated
  have closedGate : PhysicalDistanceHomotopy.Gate dim center height (1 / 2000) := by
    constructor
    · intro point member
      exact (gated.1 point member).trans (by norm_num)
    · intro beta label inside
      exact (gated.2 beta label inside).trans (by norm_num)
  obtain ⟨atlas⟩ := charts dim center normal tube
  obtain ⟨chartBound, chartNonneg, first⟩ := firstJets _ _ _ atlas height solved.1.regular
  obtain ⟨lower, upper, dataBound, lowerPos, ordered, _, data⟩ :=
    linearData dim center normal tube atlas 1 chartBound zero_lt_one le_rfl chartNonneg
  have onPatch (index : Fin atlas.count) : ∃ bound : ℝ, 0 ≤ bound ∧
      EllipticRegularity.HolderJetBound (PhysicalSchauderAtlas.ball (dim + 4) 1) 2 (1 / 8)
        bound (height ∘ (atlas.patch index).chart) := by
    have chartLaw := euler dim center normal small tube chamber (atlas.patch index) time height
      solved closedGate
    obtain ⟨rhs, equation, _, coeffBound, rhsBound⟩ :=
      data index time height solved.1.regular closedGate.1 (first index) chartLaw
    exact interiorEstimate (dim + 4) lower upper dataBound _ rhs _ (by omega) lowerPos ordered
      equation coeffBound rhsBound
  choose patchBound nonneg estimate using onPatch
  obtain ⟨cap, _, extend⟩ := extendSecond _ _ _ atlas (1 / 8) (∑ index, patchBound index)
    (by norm_num) (by norm_num) (Finset.sum_nonneg fun index _ => nonneg index)
  obtain ⟨agrees, globalBound⟩ := extend height (fun index => by
    have dominated : patchBound index ≤ ∑ other, patchBound other :=
      Finset.single_le_sum (fun other _ => nonneg other) (Finset.mem_univ index)
    refine ⟨(estimate index).regular, fun order le point member =>
      ((estimate index).bounded order le point member).trans dominated, ?_⟩
    intro point member other inside
    exact ((estimate index).holder point member other inside).trans
      (mul_le_mul_of_nonneg_right dominated (Real.rpow_nonneg (norm_nonneg _) _)))
  exact ⟨atlas.extend height, cap, agrees, globalBound⟩

end Cartan.Glue
