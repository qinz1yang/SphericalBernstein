import Cartan.Spec.cartan_moving_sharp_compact_continuation
import Cartan.Spec.folded_smoothed_chamber_hessian_budget
import Cartan.Spec.folded_prescribed_graph_energy_estimate
import Cartan.Spec.folded_sharp_graph_height_and_slope
import Cartan.Spec.folded_closed_gate_prescribed_branch
import Cartan.Spec.folded_zero_trace_endpoint_geometry
import Cartan.Spec.folded_endpoint_chamber_negative_deformation

namespace Cartan.Glue

open SharpContinuation

theorem cartan_moving_sharp_compact_continuation :
    Spec.folded_smoothed_chamber_hessian_budget →
    Spec.folded_prescribed_graph_energy_estimate →
    Spec.folded_sharp_graph_height_and_slope →
    Spec.folded_closed_gate_prescribed_branch →
    Spec.folded_zero_trace_endpoint_geometry →
    Spec.folded_endpoint_chamber_negative_deformation →
    Spec.cartan_moving_sharp_compact_continuation := by
  intro hessian energy improve continueBranch geometry negative moving dim dimension
  dsimp only
  intro forcing index tube cylinder centers tolerance positive
  have common := (hessian moving dim dimension index tube cylinder).and
    ((energy moving dim dimension forcing tube cylinder).and
    ((improve moving dim dimension forcing tube cylinder).and
    ((continueBranch moving dim dimension tube cylinder).and
    ((geometry moving dim dimension tube).and (negative moving dim dimension tube)))))
  obtain ⟨rows, force, ready, forms, estimate, gain, solve, identify, vary⟩ := common.select centers positive
  let sectionMap := Folded.roundSection moving rows
  obtain ⟨volume, energyOfHessian⟩ := estimate
  have small := energyOfHessian forms
  have strictGate : OnClosedGate dim sectionMap force (ImprovedJet (parameter dim) sectionMap) := by
    intro time interval map height solution closed
    exact gain volume time interval map height solution closed (small time interval map height solution closed)
  obtain ⟨family, heights, continuousFamily, initial, zeroHeight, branch⟩ := solve forms volume strictGate
  have atOne : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨endpoint, endpointGate⟩ := branch 1 atOne
  obtain ⟨minimal, invariant, sides⟩ := identify _ _ endpoint endpointGate
  refine ⟨family 1, ⟨rows, force, ready, family, heights, continuousFamily, initial, zeroHeight, rfl, ?_⟩,
    endpoint.embedding, minimal, invariant, sides, vary forms _ _ endpoint endpointGate⟩
  intro time interval
  obtain ⟨solution, closed⟩ := branch time interval
  have improved := strictGate time interval _ _ solution closed
  exact ⟨solution.embedding, solution.image, fun logq label inside =>
    ⟨(improved.1 logq label inside).trans_lt (by norm_num), solution.odd logq label inside⟩, solution.trace⟩

end Cartan.Glue
