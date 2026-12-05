import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- A locally Lipschitz scalar function on an open base is smooth if near every graph point its graph lies in a smooth scalar zero set with nonzero differential. -/
def lipschitz_graph_smooth_of_regular_equations : Prop :=
  ∀ (domain : Set Cartan.FoldedSlabRayCoordinates.Base) (field : Cartan.FoldedSlabRayCoordinates.Base → ℝ), IsOpen domain → LocallyLipschitzOn domain field → Cartan.FoldedSlabHeightIncidence.RegularZeros (Set.graphOn field domain) → ContDiffOn ℝ Cartan.Round.smoothOrder field domain

end Cartan.Spec
