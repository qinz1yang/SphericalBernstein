import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- Extract the compact trace and source-gradient estimates from the physical nodal certificates and choose their certified upward roots as the uniform witnesses. -/
def cartan_moving_forcing_physical_trace_gradient : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.angleCeiling moving.profile → Cartan.quarterNodes moving → Cartan.physicalNodes moving → Cartan.integralEnvelope moving → Cartan.derivativeEnvelope moving → Cartan.closedChart moving → ∀ param : ℝ, param ∈ ({3 / 7, 1 / 3, 3 / 11} : Set ℝ) → ∃ scalar gradient : ℝ, 0 ≤ scalar ∧ 0 ≤ gradient ∧ 2 * scalar < 1 / 2 ^ 30 ∧ 16 * scalar + 8 * gradient < 1 / 128 ∧ ∀ radial angularSq, Cartan.unitSquare radial angularSq → |√(radial * angularSq) * Cartan.strippedTrace moving param radial angularSq| ≤ scalar ∧ ‖Cartan.traceGrad (Cartan.strippedTrace moving param) radial angularSq‖ ≤ gradient

end Cartan.Spec
