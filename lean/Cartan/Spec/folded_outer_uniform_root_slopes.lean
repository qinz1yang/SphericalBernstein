import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- Near a compact set where the vertical derivative of a scalar distance is nonzero, evaluating a small physical perturbation at a nearby parameter preserves vertical simplicity. Both implicit derivative quotients change uniformly by at most a prescribed tolerance. -/
def folded_outer_uniform_root_slopes : Prop :=
  ∀ (dim : ℕ) (base : Set (Cartan.Sphere (dim + 5))) (trace domain : Set Cartan.FoldedOuterRootCalculus.Point) (distance : Cartan.FoldedOuterRootCalculus.Point → ℝ) (foot : Cartan.FoldedOuterRootCalculus.Point → Cartan.Vec (dim + 6)), IsCompact trace → IsOpen domain → trace ⊆ domain → ContDiffOn ℝ Cartan.Round.smoothOrder distance domain → ContDiffOn ℝ Cartan.Round.smoothOrder foot domain → (∀ point ∈ domain, foot point ∈ Cartan.Round.inSpace base) → (∀ point ∈ trace, Cartan.FoldedOuterRootCalculus.vertical distance point ≠ 0) → ∀ tolerance > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → ∀ old ∈ trace, ∀ nearby : Cartan.FoldedOuterRootCalculus.Point, dist nearby old ≤ radius → let equation := Cartan.FoldedOuterRootCalculus.residual distance foot offset; nearby ∈ domain ∧ Cartan.FoldedOuterRootCalculus.vertical equation nearby ≠ 0 ∧ ∀ axis : Fin 2, |Cartan.FoldedOuterRootCalculus.rootSlope equation nearby axis - Cartan.FoldedOuterRootCalculus.rootSlope distance old axis| ≤ tolerance

end Cartan.Spec
