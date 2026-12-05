import Cartan.Defs
import Cartan.Lib.AngularGraphAreaFactors

namespace Cartan.Spec

/-- The constant-offset slice Jacobian is twice continuously differentiable near zero. Its first two derivatives at zero are its base value times the negative shape trace and times the trace-square curvature potential, respectively. -/
def angular_parallel_slice_area_jet : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Angular.Parameter dim)) (position normal : Cartan.Angular.Family dim), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → ∀ point ∈ domain, let jacobian := fun offset => Cartan.Angular.GraphArea.sliceArea (Cartan.Angular.GraphArea.parallelFamily position normal offset) point; let shape := Cartan.Round.shape (Cartan.Angular.slice position point.1) point.2 (normal point); ContDiffAt ℝ 2 jacobian 0 ∧ HasDerivAt jacobian (jacobian 0 * (-shape.trace)) 0 ∧ HasDerivAt (deriv jacobian) (jacobian 0 * ((-shape.trace) ^ 2 - (shape * shape).trace - (dim : ℝ))) 0

end Cartan.Spec
