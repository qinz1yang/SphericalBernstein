import Cartan.Defs
import Cartan.Spec.angular_graph_density_factorization
import Cartan.Spec.angular_parallel_slice_area_jet
import Cartan.Spec.angular_parallel_transport_jet

namespace Cartan.Spec

/-- Given the density factorization and the two parallel-slice derivative formulas, the ordinary product and chain rules give the frozen quadratic coefficient at each point. -/
def angular_graph_density_second_derivative : Prop :=
  Cartan.Spec.angular_graph_density_factorization → Cartan.Spec.angular_parallel_slice_area_jet → Cartan.Spec.angular_parallel_transport_jet → ∀ (dim : ℕ) (domain : Set (Cartan.Angular.Parameter dim)) (position normal : Cartan.Angular.Family dim) (height : Cartan.Angular.Parameter dim → ℝ), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → ContDiff ℝ Cartan.Round.smoothOrder height → ∀ point ∈ domain, HasDerivAt (deriv (Cartan.Angular.GraphArea.graphDensity position normal height point)) (Cartan.Angular.coefficient position normal height point) 0

end Cartan.Spec
