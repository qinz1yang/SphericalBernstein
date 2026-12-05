import Cartan.Glue.folded_prescribed_graph_energy_estimate
import Cartan.Lib.FoldedGateTestApproximation
import Cartan.Lib.FoldedTraceEnergyReduction
import Cartan.Lib.FoldedCenterEnergyLoad
import Cartan.Lib.FoldedSharpSegmentEstimate
import Cartan.Lib.FoldedCenterTestGap

namespace Cartan.FoldedEnergyFromWeakTests

theorem estimate_of_weak_tests
    (load : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim → let param := SharpContinuation.parameter dim
      Folded.compactForceBounds moving param → Folded.BufferedTube moving param → Folded.CylinderBounds moving param →
        SharpContinuation.FineCenters moving dim (fun rows _ => FoldedCenterEnergyLoad.IntegratedLoad param (Folded.roundSection moving rows)))
    (identity : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim → Folded.BufferedTube moving (SharpContinuation.parameter dim) →
      Folded.CylinderBounds moving (SharpContinuation.parameter dim) → SharpContinuation.FineCenters moving dim (fun rows force =>
        FoldedTraceEnergyReduction.PointwiseTraceChange dim (Folded.roundSection moving rows) force)) :
    Spec.folded_prescribed_graph_energy_estimate :=
  Glue.folded_prescribed_graph_energy_estimate FoldedFinePrescribedVolume.fine_smallVolumeDerivative (FoldedCenterEnergyLoad.fine_test_bound_of_integrated_load load)
    FoldedGateTestApproximation.fine_test_closure FoldedCenterTestGap.fine_center_gap FoldedSharpSegmentEstimate.fine_area_segment_remainder (FoldedPrescribedEnergyTests.weak_residual_of_trace_identity
      (fun moving dim dimension tube cylinder => FoldedTraceEnergyReduction.fine_weak_identity_of_pointwise moving dim dimension tube
        (identity moving dim dimension tube cylinder)))

end Cartan.FoldedEnergyFromWeakTests
