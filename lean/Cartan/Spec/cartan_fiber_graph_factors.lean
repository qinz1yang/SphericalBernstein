import Cartan.Defs
import Cartan.Lib.PhysicalFiberCoordinateData
import Cartan.Spec.cartan_fiber_rank_one

namespace Cartan.Spec

/-- The potential bound makes the short parallel factors positive. Transport the meridian determinant and cometric through the frame change, and multiply the meridian area ratio by the rescaling of the three gaps and the axial power to recover the frozen graph formulas. -/
def cartan_fiber_graph_factors : Prop :=
  Cartan.Spec.cartan_fiber_rank_one → ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (beta label : ℝ), (dim = 4 ∨ dim = 6) → Cartan.PhysicalChamberForms.ChamberBounds dim center → Cartan.interior beta label → Cartan.PhysicalFiberCoordinateData.RegularSection dim center beta label → ∀ (frame : Cartan.PhysicalFiberCoordinateData.MeridianFrame (Cartan.PhysicalChamberForms.geometry dim center beta label)) (height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center), let geom := Cartan.PhysicalChamberForms.geometry dim center beta label; let scalar := Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta label; let slope := Cartan.PhysicalDistanceMassForms.sectionJet dim center height.val beta label; let graph := Cartan.physicalGeometry dim (Cartan.PhysicalDistanceHomotopy.displacedSection dim center height.val) beta label; let jet : Cartan.PhysicalDistanceMassForms.Jet (dim + 4) := (scalar, frame.liftSlope dim slope); Cartan.PhysicalDistanceMassForms.fiberPotential (frame.fullCurv dim) = geom.potential → |scalar| ≤ 1 / 100000 → frame.basis.transpose * graph.metric * frame.basis = Cartan.PhysicalFiberCoordinateData.graphGram (Cartan.PhysicalDistanceMassForms.parallelFactor frame.curvature scalar) (frame.slope slope) → graph.density = geom.density * Cartan.PhysicalDistanceMassForms.areaRatio (frame.fullCurv dim) jet ∧ Cartan.PhysicalDistanceHomotopy.distanceSquare dim center height.val beta label = Cartan.PhysicalDistanceMassForms.gaugeSquare (frame.fullCurv dim) jet

end Cartan.Spec
