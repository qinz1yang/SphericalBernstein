import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- Pull round normal tube coordinates back along a smooth sphere-valued ray family transverse to the base on a given set. The signed distance has simple vertical zeros there, and short physical graphs in the pullback domain are exactly the zeros of distance minus offset at the foot. -/
def folded_outer_tube_equation_pullback : Prop :=
  ∀ (dim : ℕ) (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.Round.ClosedSurface (dim + 4) base → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace base) normal → ∀ (ray : Cartan.FoldedOuterRootCalculus.Point → Cartan.Vec (dim + 6)) (trace source : Set Cartan.FoldedOuterRootCalculus.Point), IsOpen source → trace ⊆ source → ContDiffOn ℝ Cartan.Round.smoothOrder ray source → (∀ point ∈ source, ‖ray point‖ = 1) → (∀ point ∈ trace, ray point ∈ Cartan.Round.inSpace base ∧ inner ℝ (normal (ray point)) (Cartan.FoldedOuterRootCalculus.vertical ray point) ≠ 0) → ∃ width > (0 : ℝ), ∃ (domain : Set Cartan.FoldedOuterRootCalculus.Point) (distance : Cartan.FoldedOuterRootCalculus.Point → ℝ) (foot : Cartan.FoldedOuterRootCalculus.Point → Cartan.Vec (dim + 6)), Cartan.FoldedOuterRootCalculus.TubePullback dim base normal ray trace source domain distance foot width

end Cartan.Spec
