import Cartan.Defs
import Cartan.Lib.FoldedSlabPrescribedForce

namespace Cartan.Spec

/-- Six-jet closeness of the cap-preserving rows makes the frozen prescribed value uniformly close to its fitted value on the regular buffer and keeps the parallel Jacobian at least one half. -/
def folded_buffer_frozen_force_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ allowance : ℝ, 0 < allowance → let original := Cartan.Folded.fittedRows moving param; ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedCenterPreparation.SixJetClose original rows cutoff → let sectionMap := Cartan.Folded.roundSection moving rows; let fitted := Cartan.Folded.roundSection moving original; ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ angle : ℝ, |angle| ≤ 1 / 2 ^ 23 → |Cartan.FoldedSlabPrescribedForce.frozenForce dim sectionMap logq label angle - Cartan.FoldedSlabPrescribedForce.frozenForce dim fitted logq label angle| ≤ allowance ∧ 1 / 2 ≤ Cartan.FoldedAngularSpliceAssembly.ratio param sectionMap logq label angle

end Cartan.Spec
