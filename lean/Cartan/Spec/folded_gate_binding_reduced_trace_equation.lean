import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- A smooth matrix graph of a gate image satisfies the five-dimensional divergence equation for area with axial orbit volume included. Its prescribed source has one signed multiplier of magnitude one minus the gate time throughout the ball. -/
def folded_gate_binding_reduced_trace_equation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ state ∈ Cartan.FoldedGateImages.imageGate dim sectionMap force, ∀ (radius slab : ℝ) (height : Cartan.Vec 5 → ℝ), 0 < radius → radius < 1 / 4 → 0 < slab → slab < 1 / 4 → Cartan.BindingGateMatrixDisk.GraphOn state.2 radius slab height → ContDiffOn ℝ Cartan.DivergenceJets.smoothOrder height (Metric.ball 0 radius) → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∃ scale : ℝ, |scale| = 1 - (state.1 : ℝ) ∧ Cartan.BindingGateMatrixDisk.DiskEquation force axis scale radius height

end Cartan.Spec
