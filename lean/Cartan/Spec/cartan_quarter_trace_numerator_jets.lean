import Cartan.Defs
import Cartan.Lib.QuarterFrozenTrace

namespace Cartan.Spec

/-- At each open chamber point the cofactor numerator is spatially differentiable and real on real parameters. Its value and both first spatial derivatives are entire in the complex parameter, including at interior spline knots. -/
def cartan_quarter_trace_numerator_jets : Prop :=
  ∀ (moving : Cartan.MovingData), StrictMono moving.profile.sites → Cartan.closedChart moving → ∀ radial angularSq : ℝ, Cartan.unitSquare radial angularSq → (∀ param : ℂ, DifferentiableAt ℝ (fun point : ℝ × ℝ => Cartan.QuarterFrozenTrace.numerator moving param point.1 point.2) (radial, angularSq)) ∧ Differentiable ℂ (fun param => Cartan.QuarterFrozenTrace.numerator moving param radial angularSq) ∧ (∀ axis : Fin 2, Differentiable ℂ (fun param => Cartan.derivAxis axis (Cartan.QuarterFrozenTrace.numerator moving param) radial angularSq)) ∧ ∀ sample : ℝ, (Cartan.QuarterFrozenTrace.numerator moving (sample : ℂ) radial angularSq).im = 0

end Cartan.Spec
