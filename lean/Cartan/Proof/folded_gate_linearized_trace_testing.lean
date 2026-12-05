import Cartan.Spec.folded_gate_linearized_trace_testing
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedGateGlobalTraceOrientation

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation

theorem folded_gate_linearized_trace_testing : Cartan.Spec.folded_gate_linearized_trace_testing := by
  intro moving dim dimension param tube cylinder
  obtain ⟨initial, positive, prepare⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  have buffers : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
    refine ⟨initial, positive, ?_⟩
    intro rows force ready
    exact prepare rows (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  obtain ⟨cutoff, cutoffPos, atCenter⟩ := buffers.and (FoldedBracketingCoefficients.fine dimension tube cylinder)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  obtain ⟨buffer, bounds⟩ := atCenter rows force ready
  obtain ⟨orientation, unit, calibration⟩ := FoldedGateGlobalTraceOrientation.exists_orientation moving dim dimension tube rows caps buffer bounds.regular
  intro time map height solution gate speed smooth axis axisUnit kernel test
  exact FoldedGateTracePairingReduction.pairings_of_signed_trace (FoldedBracketingCoefficients.parameters dimension).1 tube
    (fun band => (caps band).1) buffer bounds.regular unit calibration ready.2.2.2.2.1 solution gate smooth axisUnit kernel test

end Cartan.Proof
