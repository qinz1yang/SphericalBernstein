import Cartan.Defs
import Cartan.Lib.CylinderWindowFlux

namespace Cartan.Spec

/-- For arbitrary arrays on the radial and angular faces, the sum of the signed cell boundaries equals the signed sum on the exterior faces. -/
def cylinder_window_flux_telescoping : Prop :=
  ∀ (radial : Fin 257 → Fin 56 → ℝ) (angular : Fin 256 → Fin 57 → ℝ), (∑ cell : Cartan.Cell .cylinder, Cartan.CylinderWindowFlux.cellBoundary radial angular cell) = Cartan.CylinderWindowFlux.exteriorFlux radial angular

end Cartan.Spec
