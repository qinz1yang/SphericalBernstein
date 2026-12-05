import Cartan.Defs
import Cartan.Lib.PhysicalFiberCoordinateData

namespace Cartan.Spec

/-- In any center principal meridian frame the graph metric is the diagonal matrix of squared parallel factors plus the outer product of the height covector. This follows by differentiating the section ray and using the orthogonality of the unit ray velocity to parallel tangent derivatives. -/
def cartan_fiber_displaced_gram : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (beta label : ℝ), Cartan.interior beta label → Cartan.PhysicalFiberCoordinateData.RegularSection dim center beta label → ∀ (frame : Cartan.PhysicalFiberCoordinateData.MeridianFrame (Cartan.PhysicalChamberForms.geometry dim center beta label)) (height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center), let scalar := Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta label; let slope := Cartan.PhysicalDistanceMassForms.sectionJet dim center height.val beta label; let metric := (Cartan.physicalGeometry dim (Cartan.PhysicalDistanceHomotopy.displacedSection dim center height.val) beta label).metric; frame.basis.transpose * metric * frame.basis = Cartan.PhysicalFiberCoordinateData.graphGram (Cartan.PhysicalDistanceMassForms.parallelFactor frame.curvature scalar) (frame.slope slope)

end Cartan.Spec
