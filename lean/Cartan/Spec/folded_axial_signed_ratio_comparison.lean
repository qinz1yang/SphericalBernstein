import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- For a continuous compactified height, a bound on both signed supporting amplitudes and the interface height bounds the height on the full signed end. The interface multiplier is the reciprocal of the radial profile's minimum. -/
def folded_axial_signed_ratio_comparison : Prop :=
  ∀ (height : Cartan.Field ℝ) (value : ℝ × ℝ → ℝ), Cartan.FoldedAxialBarrierContact.ExtendsHeight height value → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → ∀ size boundary threshold : ℝ, 0 ≤ size → 0 ≤ boundary → 0 ≤ threshold → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Iic (3 / 8)) size → Cartan.FoldedSharpStripEstimates.HeightOn height {(3 / 8 : ℝ)} boundary → (∀ (amp : ℝ) (site : ℝ × ℝ), 0 < |amp| → |amp| ≤ (16 / 7) * size → Cartan.FoldedAxialBarrierContact.Supports value amp site → |amp| ≤ threshold) → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Iic (3 / 8)) (max ((16 / 7) * boundary) threshold)

end Cartan.Spec
