import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- A locally Lipschitz closed-label height descends to a locally Lipschitz function on nonzero matrices. Every site has an ordered representative with the prescribed height, and every rotated unit ray attains its specified value. -/
def folded_slab_lipschitz_matrix_descent : Prop :=
  ∀ height : Cartan.Field ℝ, LocallyLipschitzOn Cartan.FoldedSlabHeightIncidence.labelStrip (Function.uncurry height) → ∃ field : Cartan.FoldedSlabRayCoordinates.Base → ℝ, LocallyLipschitzOn Cartan.FoldedSlabRayCoordinates.base field ∧ Cartan.FoldedSlabHeightIncidence.Representatives height field ∧ ∀ logq, Real.exp logq ∈ Set.Ioo (1 / 4) 13 → ∀ label ∈ Cartan.SharpContinuation.labels, ∀ rotation, field (logq, Cartan.FoldedSlabRayCoordinates.matrixDirection label rotation) = height logq label

end Cartan.Spec
