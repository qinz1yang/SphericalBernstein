import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- On the regular half of the buffered fitted center, the product of the speed factor, physical nonaxial radius and physical mean curvature trace has a uniform upper bound in absolute value strictly below the force ceiling. -/
def folded_slab_fitted_force_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∃ bound : ℝ, bound < 1 / 2 ^ 30 ∧ ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) logq label| ≤ bound

end Cartan.Spec
