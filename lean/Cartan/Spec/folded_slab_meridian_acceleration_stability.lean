import Cartan.Defs
import Cartan.Lib.FoldedSlabDistanceFrame

namespace Cartan.Spec

/-- The time-time entry at zero offset converges uniformly on the closed signed meridian of the buffer as the row six-jets approach the fitted rows. Every prepared meridian parallel is continuous up to both walls for the same cutoff. -/
def folded_slab_meridian_acceleration_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let actual := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3 : ℝ) 12 → (∀ offset : ℝ, ContinuousOn (fun label => Cartan.parallelSlice actual logq label offset) Cartan.SharpContinuation.labels) ∧ ∀ label ∈ Cartan.SharpContinuation.labels, |Cartan.FoldedSlabDistanceFrame.timeEntry actual param logq label - Cartan.FoldedSlabDistanceFrame.timeEntry (Cartan.angularSlice moving param) param logq label| ≤ tolerance)

end Cartan.Spec
