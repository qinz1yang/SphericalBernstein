import Cartan.Defs
import Cartan.Spec.cartan_quarter_trace_numerator_jets
import Cartan.Spec.cartan_quarter_trace_divider_regular

namespace Cartan.Spec

/-- At the target the frozen norms equal the original real norms. At any real quarter sample the divider ratio costs at most 32 and its two spatial derivatives contribute at most 49152 times the absolute stripped trace to the gradient bound. -/
def cartan_quarter_frozen_trace_real_comparison : Prop :=
  Cartan.Spec.cartan_quarter_trace_numerator_jets → Cartan.Spec.cartan_quarter_trace_divider_regular → ∀ (moving : Cartan.MovingData), StrictMono moving.profile.sites → Cartan.closedChart moving → Cartan.derivativeEnvelope moving → ∀ target ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ radial angularSq : ℝ, Cartan.unitSquare radial angularSq → (|Real.sqrt (radial * angularSq) * Cartan.strippedTrace moving target radial angularSq| = ‖Cartan.QuarterFrozenTrace.scalarCurve moving target radial angularSq (target : ℂ)‖ ∧ ‖Cartan.traceGrad (Cartan.strippedTrace moving target) radial angularSq‖ = ‖Cartan.QuarterFrozenTrace.gradientCurve moving target radial angularSq (target : ℂ)‖) ∧ ∀ sample ∈ Set.Icc (0 : ℝ) (1 / 4), ‖Cartan.QuarterFrozenTrace.scalarCurve moving target radial angularSq (sample : ℂ)‖ ≤ 32 * |Real.sqrt (radial * angularSq) * Cartan.strippedTrace moving sample radial angularSq| ∧ ‖Cartan.QuarterFrozenTrace.gradientCurve moving target radial angularSq (sample : ℂ)‖ ≤ 32 * ‖Cartan.traceGrad (Cartan.strippedTrace moving sample) radial angularSq‖ + 49152 * |Cartan.strippedTrace moving sample radial angularSq|

end Cartan.Spec
