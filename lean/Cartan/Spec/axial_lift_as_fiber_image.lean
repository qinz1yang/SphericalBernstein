import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- The Euclidean image of the lift is exactly the image of the closed upper half of the source times the unit fiber under the normalized lift map. -/
def axial_lift_as_fiber_image : Prop :=
  ∀ (dim : ℕ), 4 ≤ dim → ∀ surface : Set (Cartan.Sphere 6), Cartan.Round.inSpace (Cartan.Axial.lift dim surface) = Set.image2 (Cartan.Axial.liftPoint (Cartan.Axial.parameter dim)) {point ∈ Cartan.Round.inSpace surface | 0 ≤ Cartan.Round.axial point} {direction : Cartan.Round.Space dim | ‖direction‖ = 1}

end Cartan.Spec
