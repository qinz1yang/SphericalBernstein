import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- The rotated link has embedded regular patches everywhere, including where the axial sphere collapses. At a collapse, use the even radial extension law in the given fiber dimension. -/
def axial_rotated_link_regularity : Prop :=
  ∀ dim : ℕ, 4 ≤ dim → Cartan.Polar.EvenRadialExtension dim → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → Cartan.Round.Regular (dim + 4) (Cartan.Round.inSpace (Cartan.Axial.lift dim surface))

end Cartan.Spec
