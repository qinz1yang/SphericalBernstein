import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- Every point in the regular spherical band has unique positive time, unit angular, and unit fiber coordinates. -/
def cylinder_band_unique_coordinates : Prop :=
  ∀ (dim : ℕ), 2 ≤ dim → ∀ point : Cartan.Sphere (dim + 5), ‖Cartan.Round.nonaxial dim point.val‖ ∈ Set.Ioo (0 : ℝ) 1 → ∃! coord : ℝ × Cartan.Round.Space 6 × Cartan.Round.Space dim, 0 < coord.1 ∧ ‖coord.2.1‖ = 1 ∧ ‖coord.2.2‖ = 1 ∧ Cartan.Cylinder.location coord.1 coord.2.1 coord.2.2 = point.val

end Cartan.Spec
