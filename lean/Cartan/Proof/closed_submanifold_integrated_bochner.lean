import Cartan.Spec.closed_submanifold_integrated_bochner
import Cartan.Lib.ClosedGaugeIntegratedIdentity

namespace Cartan.Proof

theorem closed_submanifold_integrated_bochner : Cartan.Spec.closed_submanifold_integrated_bochner := by
  intro amb half surface distance energy scale trace drift scaleNonneg driftNonneg charts reg agrees bounds remainder
  have regular : ContDiff ℝ 2 distance := reg.of_le (by decide)
  exact ClosedGaugeBochnerEstimates.weakBound_of_integrated_identity charts regular scaleNonneg driftNonneg
    agrees bounds remainder (fun _ testReg => ClosedGaugeIntegratedIdentity.identity charts regular testReg scale trace)

end Cartan.Proof
