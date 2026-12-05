import Cartan.Spec.physical_euler_atlas_holder_lift
import Cartan.Spec.euler_patch_density_regular
import Cartan.Spec.euler_chart_holder_taylor
import Cartan.Spec.euler_patch_holder_taylor
import Cartan.Spec.euler_signed_holder_descent

namespace Cartan.Glue

theorem physical_euler_atlas_holder_lift :
    Cartan.Spec.euler_patch_density_regular →
    Cartan.Spec.euler_chart_holder_taylor →
    Cartan.Spec.euler_patch_holder_taylor →
    Cartan.Spec.euler_signed_holder_descent →
    Cartan.Spec.physical_euler_atlas_holder_lift := by
  intro density chart assemble descend
  intro dim center normal tube atlas time height strong target holder short signed
  exact descend (ℝ × strong.Carrier) dim center target
    (fun param => Cartan.PhysicalEulerAtlas.field atlas normal param.1 (height + strong.rep param.2))
    (time, 0) (assemble dim center normal atlas time height strong (fun index =>
      chart dim center normal (atlas.patch index) time height strong
        (density dim center normal tube (atlas.patch index)) holder short)) signed

end Cartan.Glue
