import Cartan.Defs
import Cartan.Lib.CylinderWindowFlux
import Cartan.Spec.cylinder_window_mass_transport

namespace Cartan.Spec

/-- Integrating the adjustment on one square subtracts its outgoing flux, with the four traces indexed by their global faces. This includes the quadratic angular taper in a focal cell. -/
def cylinder_window_cell_green : Prop :=
  Cartan.Spec.cylinder_window_mass_transport → ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → ∀ (test : Cartan.Folded.chamberTests) (cell : Cartan.Cell .cylinder), Cartan.CylinderWindowFlux.cellEnergy moving param ref upper flux true test cell = Cartan.CylinderWindowFlux.cellEnergy moving param ref upper flux false test cell - Cartan.CylinderWindowFlux.cellBoundary (Cartan.CylinderWindowFlux.radialFace param ref upper flux test) (Cartan.CylinderWindowFlux.angularFace param ref upper flux test) cell

end Cartan.Spec
