import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- A unique simple root of a smooth scalar equation, selected over the closed label interval, is continuous there and smooth on the positive chamber. The equation is defined on an open set in signed coordinates. -/
def folded_outer_readout_local_regularity : Prop :=
  ∀ (zone : Set ℝ) (domain : Set Cartan.FoldedOuterRootCalculus.Point) (equation : Cartan.FoldedOuterRootCalculus.Point → ℝ) (angle : Cartan.Field ℝ), IsOpen zone → IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → Cartan.FoldedOuterRootCalculus.SimpleRootOn zone Cartan.SharpContinuation.labels angle domain equation → (∀ logq ∈ zone, ∀ label ∈ Cartan.SharpContinuation.labels, ∀ amount : ℝ, Cartan.FoldedOuterRootCalculus.site logq label amount ∈ domain → equation (Cartan.FoldedOuterRootCalculus.site logq label amount) = 0 → amount = angle logq label) → ContinuousOn (Function.uncurry angle) (Set.prod zone Cartan.SharpContinuation.labels) ∧ ContDiffOn ℝ Cartan.Round.smoothOrder (Function.uncurry angle) (Set.prod zone (Set.Ioo (0 : ℝ) (Real.pi / 6)))

end Cartan.Spec
