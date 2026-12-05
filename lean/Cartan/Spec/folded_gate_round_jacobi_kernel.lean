import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- A smooth signed physical speed annihilated by the forced normal Jacobi operator on a closed-gate solution vanishes on its image, provided the bounded angular kernel is trivial. -/
def folded_gate_round_jacobi_kernel : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → Cartan.FoldedGateImages.KernelOnGate dim sectionMap force → ∀ (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ normal, Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → Cartan.FoldedGateNormalChart.MeridianAlignment dim sectionMap height normal → Cartan.FoldedGateNormalChart.JacobiKernelZero dim (Set.range map) normal force time

end Cartan.Spec
