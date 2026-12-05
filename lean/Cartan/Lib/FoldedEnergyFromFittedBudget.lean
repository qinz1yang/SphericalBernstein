import Cartan.Glue.folded_prescribed_graph_energy_estimate
import Cartan.Lib.FoldedCenterLoadComparison
import Cartan.Lib.FoldedGateTestApproximation
import Cartan.Lib.FoldedCenterTestGap
import Cartan.Lib.FoldedSharpSegmentEstimate
import Cartan.Lib.FoldedOrientedWeakEnergy

namespace Cartan.FoldedEnergyFromFittedBudget

open Folded SharpContinuation FoldedCenterLoadComparison

theorem estimate_of_fitted_budget (fitted : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim →
    let param := parameter dim
    compactForceBounds moving param → BufferedTube moving param → CylinderBounds moving param → FittedBudget moving param) :
    Spec.folded_prescribed_graph_energy_estimate :=
  Glue.folded_prescribed_graph_energy_estimate FoldedFinePrescribedVolume.fine_smallVolumeDerivative
    (fun moving dim dimension force tube cylinder => transfer_fitted dimension tube cylinder (fitted moving dim dimension force tube cylinder))
    FoldedGateTestApproximation.fine_test_closure FoldedCenterTestGap.fine_center_gap
    FoldedSharpSegmentEstimate.fine_area_segment_remainder FoldedOrientedWeakEnergy.weak_residual

end Cartan.FoldedEnergyFromFittedBudget
