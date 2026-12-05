import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- On chamber representatives the ambient involution negates and reverses the eigenvalues, preserves the axial radius, and negates the height. -/
def cartan_chamber_signed_reflection : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (point : Cartan.Sphere (k + 5)) coord, Cartan.Polar.chamber coord → Cartan.Polar.SameOrbit k point.val (Cartan.Polar.sectionPoint k coord) → Cartan.Polar.chamber (Cartan.Polar.signedReflection coord) ∧ Cartan.Polar.SameOrbit k (Cartan.sigma point).val (Cartan.Polar.sectionPoint k (Cartan.Polar.signedReflection coord))

end Cartan.Spec
