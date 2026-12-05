import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- Ordered trace-free eigenvalues, the nonnegative axial radius and the scalar coordinate give a unique chamber representative, with explicit action of the involution. Jointly smooth wall-even functions extend invariantly across the singular orbits, and reversal of a global coorientation exchanges the two complementary domains. -/
def cartan_polar_section_and_reflection : Prop :=
  ∀ (k : ℕ), 1 ≤ k → Cartan.Polar.EvenRadialExtension k ∧ (∀ point : Cartan.Sphere (k + 5), ∃! coord : Cartan.Round.Space 4, Cartan.Polar.chamber coord ∧ ‖coord‖ = 1 ∧ Cartan.Polar.SameOrbit k point.val (Cartan.Polar.sectionPoint k coord)) ∧ (∀ (point : Cartan.Sphere (k + 5)) coord, Cartan.Polar.chamber coord → Cartan.Polar.SameOrbit k point.val (Cartan.Polar.sectionPoint k coord) → Cartan.Polar.chamber (Cartan.Polar.signedReflection coord) ∧ Cartan.Polar.SameOrbit k (Cartan.sigma point).val (Cartan.Polar.sectionPoint k (Cartan.Polar.signedReflection coord))) ∧ (∀ restricted : Cartan.Round.Space 4 → ℝ, Cartan.Polar.EquivariantExtension k restricted ↔ ContDiff ℝ Cartan.Round.smoothOrder restricted ∧ Cartan.Polar.WallSymmetries restricted) ∧ ∀ (surface : Set (Cartan.Sphere (k + 5))) normal, Cartan.Round.ClosedSurface (k + 4) surface → IsConnected surface → Cartan.sigma '' surface = surface → Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → (∀ point ∈ surface, normal (Cartan.sigma point).val = -Cartan.Polar.reflectVector k (normal point.val)) → Cartan.exchangesSides surface

end Cartan.Spec
