import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- Transfer the 129 quarter-interval energy checks to every parameter in the interval by Hilbert-valued ellipse approximation and cosine sampling, retaining the strict forcing margin. -/
def cartan_moving_forcing_quarter_energy : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.angleCeiling moving.profile → Cartan.quarterNodes moving → Cartan.physicalNodes moving → Cartan.integralEnvelope moving → Cartan.derivativeEnvelope moving → Cartan.closedChart moving → ∀ param : ℝ, param ∈ Set.Icc (0 : ℝ) (1 / 4) → Cartan.forcingEnergy moving param < ENNReal.ofReal (((1 : ℝ) / 2 ^ 52) ^ 2)

end Cartan.Spec
