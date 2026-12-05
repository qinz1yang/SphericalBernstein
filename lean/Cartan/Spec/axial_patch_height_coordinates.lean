import Cartan.Defs
import Cartan.Lib.RoundAxialCoordinates

namespace Cartan.Spec

/-- The tangent projection of the unit height axis has chart coefficients solving the Gram system for the height derivatives. Its squared length is one minus the squared heights of the radius and the unit normal. -/
def axial_patch_height_coordinates : Prop :=
  ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (patch : Cartan.Round.Patch 5 7), patch.At (Cartan.Round.inSpace surface) point → ∀ normalVector : Cartan.Round.Space 7, Cartan.Round.NormalAt patch normalVector → let slope := fun index : Fin 5 => Cartan.Round.axial (Cartan.Round.first patch.chart patch.base index); ∃ coeff : Fin 5 → ℝ, (Cartan.Round.metric patch.chart patch.base).mulVec coeff = slope ∧ dotProduct slope coeff = 1 - (Cartan.Round.axial point) ^ 2 - (Cartan.Round.axial normalVector) ^ 2

end Cartan.Spec
