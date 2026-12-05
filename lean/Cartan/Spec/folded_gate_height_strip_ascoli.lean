import Cartan.Defs
import Cartan.Lib.FoldedGateHeightLimits

namespace Cartan.Spec

/-- A uniformly bounded sequence of signed heights with the stated Lipschitz estimates has a subsequence converging uniformly on every left half-strip to a continuous odd height. -/
def folded_gate_height_strip_ascoli : Prop :=
  ∀ (heights : ℕ → Cartan.Field ℝ) (bound : ℝ), (∀ index, Cartan.FoldedGateHeightLimits.SignedContinuous (heights index)) → (∀ index logq label, label ∈ Cartan.SharpContinuation.labels → |heights index logq label| ≤ bound) → Cartan.FoldedGateHeightLimits.ExpStripControl heights → ∃ (select : ℕ → ℕ) (height : Cartan.Field ℝ), StrictMono select ∧ Cartan.FoldedGateHeightLimits.SignedContinuous height ∧ Cartan.FoldedGateHeightLimits.StripLimit (fun index => heights (select index)) height

end Cartan.Spec
