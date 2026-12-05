import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- The regular spherical band has unique time, angle and fiber coordinates. Their differential gives the round metric and the five-dimensional chart density at fixed fiber direction. -/
def cylinder_band_coordinate_geometry : Prop :=
  ∀ k : ℕ, 2 ≤ k → Cartan.Cylinder.CoordinateGeometry k

end Cartan.Spec
