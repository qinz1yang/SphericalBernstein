import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- Every point of a regular lift lies in the Euclidean closure of the positive-height lifts. A patch avoiding them would immerse an open set of dimension greater than six into the six-dimensional zero-axial subspace. -/
def axial_positive_fiber_image_dense : Prop :=
  ∀ (dim : ℕ), 4 ≤ dim → ∀ surface : Set (Cartan.Sphere 6), Cartan.Round.Regular (dim + 4) (Cartan.Round.inSpace (Cartan.Axial.lift dim surface)) → Cartan.Round.inSpace (Cartan.Axial.lift dim surface) ⊆ closure (Set.image2 (Cartan.Axial.liftPoint (Cartan.Axial.parameter dim)) (Cartan.Axial.positivePart surface) {direction : Cartan.Round.Space dim | ‖direction‖ = 1})

end Cartan.Spec
