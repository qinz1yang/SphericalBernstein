import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- Transfer the sampled compact trace and source-gradient bounds to every quarter-interval parameter, freezing the spatial divider and using the derivative envelope to control its variation. -/
def cartan_moving_forcing_quarter_trace_gradient : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.angleCeiling moving.profile → Cartan.quarterNodes moving → Cartan.physicalNodes moving → Cartan.integralEnvelope moving → Cartan.derivativeEnvelope moving → Cartan.closedChart moving → ∀ param : ℝ, param ∈ Set.Icc (0 : ℝ) (1 / 4) → ∃ scalar gradient : ℝ, 0 ≤ scalar ∧ 0 ≤ gradient ∧ 2 * scalar < 1 / 2 ^ 30 ∧ 16 * scalar + 8 * gradient < 1 / 128 ∧ ∀ radial angularSq, Cartan.unitSquare radial angularSq → |√(radial * angularSq) * Cartan.strippedTrace moving param radial angularSq| ≤ scalar ∧ ‖Cartan.traceGrad (Cartan.strippedTrace moving param) radial angularSq‖ ≤ gradient

end Cartan.Spec
