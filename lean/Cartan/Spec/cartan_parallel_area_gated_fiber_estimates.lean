import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- The parallel-factor area integrand satisfies the normalized Hessian perturbation bound along a gated radial jet segment and the gated pointwise area times squared distance bound. -/
def cartan_parallel_area_gated_fiber_estimates : Prop :=
  ∀ size : ℕ, (size = 8 ∨ size = 10) → Cartan.PhysicalDistanceMassForms.HasFiberEstimates size

end Cartan.Spec
