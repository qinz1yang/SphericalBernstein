import Cartan.Defs
import Cartan.Lib.AngularGraphAreaFactors

namespace Cartan.Spec

/-- Near zero amplitude the graph density factors into the area of the constant-offset angular slice and an explicit square root involving the angular gradient and the transported height derivative. -/
def angular_graph_density_factorization : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Angular.Parameter dim)) (position normal : Cartan.Angular.Family dim) (height : Cartan.Angular.Parameter dim → ℝ), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → ContDiff ℝ Cartan.Round.smoothOrder height → ∀ point ∈ domain, Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Angular.GraphArea.graphDensity position normal height point) (fun amplitude => let parallel := Cartan.Angular.GraphArea.parallelFamily position normal (amplitude * height point); let speed := Cartan.Angular.GraphArea.normalSpeed position normal point; Cartan.Angular.GraphArea.sliceArea parallel point * Real.sqrt (1 + amplitude ^ 2 * Cartan.Angular.GraphArea.gradientPairing parallel height height point + (speed + amplitude * Cartan.Angular.GraphArea.transportedDerivative parallel height point) ^ 2))

end Cartan.Spec
