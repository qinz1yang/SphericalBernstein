import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- Read the raw integrated-energy certificates at the three requested physical nodes and compare their rational roots with the target threshold. -/
def cartan_moving_forcing_physical_energy : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.angleCeiling moving.profile → Cartan.quarterNodes moving → Cartan.physicalNodes moving → Cartan.integralEnvelope moving → Cartan.derivativeEnvelope moving → Cartan.closedChart moving → ∀ param : ℝ, param ∈ ({3 / 7, 1 / 3, 3 / 11} : Set ℝ) → Cartan.forcingEnergy moving param < ENNReal.ofReal (((1 : ℝ) / 2 ^ 52) ^ 2)

end Cartan.Spec
