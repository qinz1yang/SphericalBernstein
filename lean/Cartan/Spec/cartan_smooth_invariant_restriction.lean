import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- Restricting a smooth invariant field to the full linear section gives a jointly smooth function invariant under permutations of the eigenvalues and reversal of the axial sign. -/
def cartan_smooth_invariant_restriction : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ restricted : Cartan.Round.Space 4 → ℝ, Cartan.Polar.EquivariantExtension k restricted → ContDiff ℝ Cartan.Round.smoothOrder restricted ∧ Cartan.Polar.WallSymmetries restricted

end Cartan.Spec
