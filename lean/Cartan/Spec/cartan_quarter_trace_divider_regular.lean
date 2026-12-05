import Cartan.Defs
import Cartan.Lib.QuarterFrozenTrace

namespace Cartan.Spec

/-- The real spatial divider at each quarter parameter is positive and differentiable on the open chamber, including across the simple spline knots. -/
def cartan_quarter_trace_divider_regular : Prop :=
  ∀ (moving : Cartan.MovingData), StrictMono moving.profile.sites → Cartan.closedChart moving → Cartan.derivativeEnvelope moving → ∀ target ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ radial angularSq : ℝ, Cartan.unitSquare radial angularSq → 0 < Cartan.QuarterFrozenTrace.divider moving target radial angularSq ∧ DifferentiableAt ℝ (fun point : ℝ × ℝ => Cartan.QuarterFrozenTrace.divider moving target point.1 point.2) (radial, angularSq)

end Cartan.Spec
