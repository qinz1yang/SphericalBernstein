import Cartan.Defs
import Cartan.Lib.MeridianAngularCube

namespace Cartan.Spec

/-- The meridian chart is continuously differentiable even at angular faces over interior sites. On the open product it is immersive and its Jacobian is the reference angular Jacobian times the physical density. -/
def meridian_angle_block_jacobian : Prop :=
  ∀ (dim : ℕ) (axis : Cartan.MeridianAngularCube.AxisChart dim) (flag : Cartan.MeridianAngularCube.FlagChart) (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedEndpointOrbits.RegularMeridian sectionMap → let chart := Cartan.MeridianAngularCube.chart axis flag sectionMap; (∀ param ∈ Cartan.MeridianAngularCube.closedDomain dim, ContDiffAt ℝ 1 chart param) ∧ ∀ param ∈ Cartan.MeridianAngularCube.openDomain dim, let site := Cartan.MeridianAngularCube.site dim param; Function.Injective (fderiv ℝ chart param) ∧ (fderiv ℝ chart param).normDet = Cartan.MeridianAngularCube.referenceWeight axis flag (Cartan.MeridianAngularCube.angular dim param) * (Cartan.physicalGeometry (dim + 1) sectionMap site.1 site.2).density

end Cartan.Spec
