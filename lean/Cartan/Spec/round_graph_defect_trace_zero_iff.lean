import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- A section representing the patch defect vanishes exactly when an arbitrary ambient offset with the same trace as the height satisfies the signed equation. This equivalence is pointwise in time and height. -/
def round_graph_defect_trace_zero_iff : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (height : collar.sections 2) (value : collar.sections 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force (time : ℝ) (collar.rep height) (collar.rep value) → ∀ offset : Cartan.Vec (dim + 6) → ℝ, Set.EqOn offset (collar.rep height) (Cartan.Round.inSpace surface) → (value = 0 ↔ Cartan.FoldedGateNormalChart.SignedEquation dim surface normal force time offset)

end Cartan.Spec
