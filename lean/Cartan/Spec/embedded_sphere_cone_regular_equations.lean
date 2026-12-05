import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- Near each point of the positive cone over a smoothly embedded hypersphere there is a smooth scalar equation with nonzero differential that vanishes on the cone. -/
def embedded_sphere_cone_regular_equations : Prop :=
  ∀ (dim : ℕ) (map : Cartan.Sphere dim → Cartan.Sphere (dim + 1)), Cartan.Round.Embedding map → Cartan.FoldedSlabHeightIncidence.RegularZeros (Cartan.FoldedSlabHeightIncidence.sphereCone (Set.range map))

end Cartan.Spec
