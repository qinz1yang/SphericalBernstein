import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- In inverse radial coordinates the prescribed physical trace, multiplied by its parallel weight, is one minus the solution time times the sum of the sampled volume error and the weighted zero-graph trace. -/
def folded_prescribed_trace_volume_balance : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let weight := Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label; let traceAt := fun field => Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap field logq label; weight (height logq label) * traceAt height = (1 - time) * (Cartan.Folded.volumeError param sectionMap force axis ![logq, label, height logq label, 0, 0, 0] + weight 0 * traceAt 0)

end Cartan.Spec
