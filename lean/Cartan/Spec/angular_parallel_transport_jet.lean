import Cartan.Defs
import Cartan.Lib.AngularGraphAreaFactors

namespace Cartan.Spec

/-- The transported derivative and squared angular gradient vary smoothly to second order with the offset. The offset derivative of the transported derivative pairs the gradients of normal speed and height in the base metric. -/
def angular_parallel_transport_jet : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Angular.Parameter dim)) (position normal : Cartan.Angular.Family dim) (height : Cartan.Angular.Parameter dim → ℝ), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → ContDiff ℝ Cartan.Round.smoothOrder height → ∀ point ∈ domain, let parallel := Cartan.Angular.GraphArea.parallelFamily position normal; let transported := fun offset => Cartan.Angular.GraphArea.transportedDerivative (parallel offset) height point; ContDiffAt ℝ 2 transported 0 ∧ ContDiffAt ℝ 2 (fun offset => Cartan.Angular.GraphArea.gradientPairing (parallel offset) height height point) 0 ∧ HasDerivAt transported (Cartan.Angular.GraphArea.gradientPairing position (Cartan.Angular.GraphArea.normalSpeed position normal) height point) 0

end Cartan.Spec
