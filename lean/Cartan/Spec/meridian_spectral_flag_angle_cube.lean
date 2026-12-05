import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- There is a family of rotations with continuously differentiable entries whose conjugates of a fixed simple diagonal cover its orbit on the closed three-cube. The conjugate map is one-to-one and has full rank on the open cube. -/
def meridian_spectral_flag_angle_cube : Prop :=
  Nonempty Cartan.MeridianAngularCube.FlagChart

end Cartan.Spec
