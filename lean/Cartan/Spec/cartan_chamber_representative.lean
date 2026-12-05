import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- Every spherical orbit has a unique unit representative in the chamber of decreasing trace-free eigenvalues and nonnegative axial radius. -/
def cartan_chamber_representative : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ point : Cartan.Sphere (k + 5), ∃! coord : Cartan.Round.Space 4, Cartan.Polar.chamber coord ∧ ‖coord‖ = 1 ∧ Cartan.Polar.SameOrbit k point.val (Cartan.Polar.sectionPoint k coord)

end Cartan.Spec
