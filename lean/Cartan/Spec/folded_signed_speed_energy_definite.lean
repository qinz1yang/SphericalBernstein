import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- Zero center energy forces a continuous signed speed with normalized jet bounds to vanish at every closed label, including the focal endpoints. -/
def folded_signed_speed_energy_definite : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth speed → ContinuousOn (Function.uncurry speed) (Set.prod (Set.univ : Set ℝ) Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → speed logq (-label) = -speed logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap speed → Cartan.FoldedEnergyTesting.energyNorm param sectionMap speed = 0 → ∀ logq label, label ∈ Cartan.SharpContinuation.labels → speed logq label = 0)

end Cartan.Spec
