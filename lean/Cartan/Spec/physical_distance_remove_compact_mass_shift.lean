import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- The frozen kernel hypothesis gives injectivity on trace fields. The Fredholm alternative then removes a compact shift from an invertible shifted Hessian. -/
def physical_distance_remove_compact_mass_shift : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (height : Cartan.PhysicalDistanceHomotopy.Height k) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (inclusion linearization : strong.Carrier →L[ℝ] target.Carrier) (shift : ℝ), Cartan.PhysicalDistanceSchauder.RepresentsHessian height strong target linearization → Cartan.PhysicalDistanceHomotopy.TrivialKernel k center height → IsCompactOperator inclusion → (linearization + shift • inclusion).IsInvertible → linearization.IsInvertible

end Cartan.Spec
