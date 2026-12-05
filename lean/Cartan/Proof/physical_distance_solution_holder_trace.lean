import Cartan.Lib.PhysicalDistanceHolderTraceConditional
import Cartan.Proof.positive_regular_meridian_area_formula

namespace Cartan.Proof

theorem physical_distance_solution_holder_trace :
    Cartan.Spec.physical_distance_solution_holder_trace :=
  Cartan.PhysicalDistanceHolderTraceConditional.of_positive_regular_meridian_area_formula
    Cartan.Proof.positive_regular_meridian_area_formula

end Cartan.Proof
