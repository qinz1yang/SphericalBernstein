import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- A jointly smooth function on the full section invariant under eigenvalue permutations and the axial sign has a smooth invariant extension to the whole representation. -/
def cartan_smooth_wall_even_extension : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ restricted : Cartan.Round.Space 4 → ℝ, ContDiff ℝ Cartan.Round.smoothOrder restricted ∧ Cartan.Polar.WallSymmetries restricted → Cartan.Polar.EquivariantExtension k restricted

end Cartan.Spec
