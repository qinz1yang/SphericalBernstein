import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- Every continuous signed chamber speed smooth on the open chamber and satisfying the normalized jet bounds is a limit of compact interior tests in the prepared center energy. -/
def folded_signed_speed_test_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth speed → ContinuousOn (Function.uncurry speed) (Set.prod (Set.univ : Set ℝ) Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → speed logq (-label) = -speed logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap speed → Cartan.FoldedEnergyTesting.InTestClosure param sectionMap speed)

end Cartan.Spec
