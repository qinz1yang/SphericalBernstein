import Cartan.Defs
import Cartan.Spec.cartan_cylinder_level_equation
import Cartan.Lib.CylinderDriftScalingLimits
import Cartan.Lib.CylinderLevelMinimality

namespace Cartan.Proof

theorem cartan_cylinder_level_equation : Cartan.Spec.cartan_cylinder_level_equation := by
  refine ⟨Cartan.Cylinder.gaussianCylinderLimit_holds, fun k hk =>
    ⟨Cartan.Cylinder.coordinateGeometry_holds k (by omega),
      Cartan.Cylinder.scalingLaws_of_two_le k hk, ?_⟩⟩
  intro domain equation hdom hsm hgrad
  exact Cartan.Cylinder.lifted_level_equation k (by omega) hdom hsm hgrad

end Cartan.Proof
