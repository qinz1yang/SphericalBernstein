import Cartan.Spec.cartan_folded_base_smooth_position
import Cartan.Lib.PhysicalBaseInvariantRay
import Cartan.Lib.PhysicalFoldedCoefficientLift

namespace Cartan.Proof

theorem cartan_folded_base_smooth_position : Cartan.Spec.cartan_folded_base_smooth_position := by
  intro dim center allowed bounds
  exact PhysicalFoldedCoefficientLift.realize (by omega : 0 < dim)
    (PhysicalBaseInvariantRay.coefficients center) (fun beta label => (physicalFrame center beta label).1)
    (PhysicalBaseInvariantRay.regular_at_parameters center bounds.1.1 bounds.1.2.1)
    (PhysicalBaseInvariantRay.position_sample center) (PhysicalBaseInvariantRay.position_unit center)

end Cartan.Proof
