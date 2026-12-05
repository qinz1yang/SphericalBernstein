import Cartan.Defs
import Cartan.Lib.MovingAngularTubeJets

namespace Cartan.Spec

/-- The explicit finite-sum trace coefficient, with the specified tangent ratio at zero, is continuous there for every choice of center data. -/
def angular_parallel_trace_coefficient_continuity : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), ContinuousAt (tube.traceCoefficient base curvatures) 0

end Cartan.Spec
