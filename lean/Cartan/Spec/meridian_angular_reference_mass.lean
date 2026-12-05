import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- The angular Jacobian at the reference sample is continuous and its normalized integral over the open angular cube is strictly positive. -/
def meridian_angular_reference_mass : Prop :=
  ∀ (dim : ℕ) (axis : Cartan.MeridianAngularCube.AxisChart dim) (flag : Cartan.MeridianAngularCube.FlagChart), let weight := Cartan.MeridianAngularCube.referenceWeight axis flag; Continuous weight ∧ 0 < Cartan.MeridianAngularCube.factor dim weight

end Cartan.Spec
