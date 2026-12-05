import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- A regular equation for the ambient carrier pulls back to a regular equation on the graph in source coordinates. All unit axial directions occur over each graph point. -/
def folded_slab_axial_equation_pullback : Prop :=
  ∀ (dim : ℕ), 0 < dim → ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (chart : Cartan.FoldedSlabRayCoordinates.Chart param sectionMap) (field : Cartan.FoldedSlabRayCoordinates.Base → ℝ) (carrier : Set (Cartan.Vec (dim + 6))), Cartan.FoldedSlabHeightIncidence.RegularZeros carrier → Cartan.FoldedSlabHeightIncidence.Incidence chart.forward field carrier → Cartan.FoldedSlabHeightIncidence.RegularZeros (Set.graphOn field Cartan.FoldedSlabRayCoordinates.base)

end Cartan.Spec
