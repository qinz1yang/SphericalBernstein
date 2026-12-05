import Cartan.Defs
import Cartan.Spec.cartan_quarter_trace_numerator_jets
import Cartan.Spec.cartan_quarter_trace_divider_regular
import Cartan.Lib.AxialPolynomialSampling

namespace Cartan.Spec

/-- Freezing the entire spatial divider gives scalar and two-component gradient curves satisfying the radius-eight Bernstein ellipse bounds after the affine parameter change. The bounds are respectively two to the powers 49 and 65. -/
def cartan_quarter_frozen_trace_ellipse : Prop :=
  Cartan.Spec.cartan_quarter_trace_numerator_jets → Cartan.Spec.cartan_quarter_trace_divider_regular → ∀ (moving : Cartan.MovingData), StrictMono moving.profile.sites → Cartan.closedChart moving → Cartan.derivativeEnvelope moving → ∀ target ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ radial angularSq : ℝ, Cartan.unitSquare radial angularSq → Cartan.AxialSampling.ellipseBound (fun point : ℂ => Cartan.QuarterFrozenTrace.scalarCurve moving target radial angularSq ((1 - point) / 8)) 8 (2 ^ 49) ∧ Cartan.AxialSampling.ellipseBound (fun point : ℂ => Cartan.QuarterFrozenTrace.gradientCurve moving target radial angularSq ((1 - point) / 8)) 8 (2 ^ 65)

end Cartan.Spec
