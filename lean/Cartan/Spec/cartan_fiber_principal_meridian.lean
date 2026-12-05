import Cartan.Defs
import Cartan.Lib.PhysicalFiberCoordinateData

namespace Cartan.Spec

/-- Diagonalize the symmetric meridian second form in a Gram-orthonormal basis. Append the three gap curvatures and the axial curvature with its multiplicity to recover the frozen trace and potential, and express the center cometric as the squared norm of the lifted covector. -/
def cartan_fiber_principal_meridian : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (beta label : ℝ), (dim = 4 ∨ dim = 6) → Cartan.PhysicalFiberCoordinateData.RegularSection dim center beta label → let geom := Cartan.PhysicalChamberForms.geometry dim center beta label; ∃ frame : Cartan.PhysicalFiberCoordinateData.MeridianFrame geom, Cartan.PhysicalDistanceMassForms.fiberPotential (frame.fullCurv dim) = geom.potential ∧ Cartan.PhysicalDistanceMassForms.fiberTrace (frame.fullCurv dim) = geom.trace ∧ ∀ slope, ‖frame.liftSlope dim slope‖ ^ 2 = Cartan.quadratic geom.metric⁻¹ slope

end Cartan.Spec
