import Cartan.Spec.regular_ray_gram_density_c2
import Cartan.Lib.PhysicalSlopeRayDensity

namespace Cartan.Proof

theorem regular_ray_gram_density_c2 : Cartan.Spec.regular_ray_gram_density_c2 := by
  intro dim amb param field paramRegular rayRegular jet member
  exact (PhysicalSlopeRayDensity.density_regular paramRegular rayRegular
    (jet := jet) member.1 member.2).contDiffWithinAt

end Cartan.Proof
