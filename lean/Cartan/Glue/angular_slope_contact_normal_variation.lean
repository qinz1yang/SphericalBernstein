import Cartan.Spec.angular_slope_contact_normal_variation
import Cartan.Spec.angular_slope_contact_graph_normal_derivative_bound
import Cartan.Spec.angular_slope_contact_parallel_normal_derivative_difference_bound

namespace Cartan.Glue

theorem angular_slope_contact_normal_variation :
    Cartan.Spec.angular_slope_contact_graph_normal_derivative_bound →
      Cartan.Spec.angular_slope_contact_parallel_normal_derivative_difference_bound →
        Cartan.Spec.angular_slope_contact_normal_variation := by
  intro graphNormalBound normalDifferenceBound
  intro size graph point scale curvature hCarrier hPositivePairing hSlope hHessian hScale hMaximum
  dsimp [Cartan.Spec.angular_slope_contact_normal_variation]
  refine ⟨?_, ?_⟩
  · exact graphNormalBound size graph point scale curvature hCarrier hPositivePairing hSlope hHessian hScale hMaximum
  · exact normalDifferenceBound size graph point scale curvature hCarrier hPositivePairing hSlope hHessian hScale hMaximum

end Cartan.Glue
