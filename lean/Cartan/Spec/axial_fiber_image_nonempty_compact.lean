import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- For a compact nonempty reflection-invariant source, the fiber image identity gives a nonempty compact lift in the target sphere. -/
def axial_fiber_image_nonempty_compact : Prop :=
  ∀ (dim : ℕ), 4 ≤ dim → ∀ surface : Set (Cartan.Sphere 6), Cartan.Round.axisReflection '' Cartan.Round.inSpace surface = Cartan.Round.inSpace surface → surface.Nonempty → IsCompact surface → Cartan.Round.inSpace (Cartan.Axial.lift dim surface) = Set.image2 (Cartan.Axial.liftPoint (Cartan.Axial.parameter dim)) {point ∈ Cartan.Round.inSpace surface | 0 ≤ Cartan.Round.axial point} {direction : Cartan.Round.Space dim | ‖direction‖ = 1} → (Cartan.Axial.lift dim surface).Nonempty ∧ IsCompact (Cartan.Axial.lift dim surface)

end Cartan.Spec
