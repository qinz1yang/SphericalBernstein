import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- In each required axial dimension a continuously differentiable unit-vector map covers the sphere on the closed cube. On the open cube the map is injective and has full rank. -/
def meridian_axial_angle_cube : Prop :=
  ∀ dim : ℕ, (dim = 3 ∨ dim = 5) → Nonempty (Cartan.MeridianAngularCube.AxisChart dim)

end Cartan.Spec
