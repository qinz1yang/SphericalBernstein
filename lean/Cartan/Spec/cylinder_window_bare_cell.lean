import Cartan.Defs
import Cartan.Lib.CylinderWindowFlux
import Cartan.Spec.cylinder_window_mass_transport

namespace Cartan.Spec

/-- On one unit cell the unadjusted diagonal form at the conjugated height equals the physical density pulled back with both coordinate widths. -/
def cylinder_window_bare_cell : Prop :=
  Cartan.Spec.cylinder_window_mass_transport → ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → ∀ (test : Cartan.Folded.chamberTests) (cell : Cartan.Cell .cylinder), Cartan.CylinderWindowFlux.cellEnergy moving param ref upper flux false test cell = Cartan.CylinderWindowFlux.physicalCell moving param upper test cell

end Cartan.Spec
