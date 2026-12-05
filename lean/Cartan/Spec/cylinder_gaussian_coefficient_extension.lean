import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- The three rescaled coefficients are jointly smooth up to zero scale on positive radii and have the stated Gaussian values there. -/
def cylinder_gaussian_coefficient_extension : Prop :=
  Cartan.Cylinder.GaussianCylinderLimit

end Cartan.Spec
