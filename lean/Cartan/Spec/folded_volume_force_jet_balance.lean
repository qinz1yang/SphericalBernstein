import Cartan.Defs
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- The prepared volume error equals the parallel Jacobian times the difference of the sampled and frozen forces. Their six coordinate derivatives satisfy the product rule at every regular chart site. -/
def folded_volume_force_jet_balance : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → let sampled := Cartan.FoldedTubeVolumeJets.chartLift (Cartan.FoldedPrescribedCylinderPullback.sampledForce param sectionMap axis force); let frozen := Cartan.FoldedTubeVolumeJets.chartLift (Cartan.FoldedSlabPrescribedForce.frozenForce dim sectionMap); let jac := Cartan.FoldedTubeVolumeJets.chartLift (Cartan.FoldedAngularSpliceAssembly.ratio param sectionMap); let err := Cartan.Folded.volumeError param sectionMap force axis; ∀ logq label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, angle, 0, 0, 0]; err coord = jac coord * (sampled coord - frozen coord) ∧ Cartan.coordinateDeriv err coord = jac coord • (Cartan.coordinateDeriv sampled coord - Cartan.coordinateDeriv frozen coord) + (sampled coord - frozen coord) • Cartan.coordinateDeriv jac coord)

end Cartan.Spec
