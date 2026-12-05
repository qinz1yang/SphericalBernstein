import Cartan.Defs
import Cartan.Lib.FoldedCayleyMatrixScalarChart

namespace Cartan.Spec

/-- Projection onto the four retained matrix coordinates is smooth in the Cayley variables at every diagonal sample. With time and height retained, its differential is invertible at regular positive labels. -/
def folded_cayley_source_hemisphere_differential : Prop :=
  ∀ site : Cartan.Coords 3, let chart := Cartan.FoldedCayleyMatrixScalarChart.sourceChart; let coord := Cartan.BindingMeridianBlockAlgebra.extend site; ContDiffAt ℝ 3 chart coord ∧ (Cartan.FoldedFrozenJetWindow.Regular site → (fderiv ℝ chart coord).IsInvertible)

end Cartan.Spec
