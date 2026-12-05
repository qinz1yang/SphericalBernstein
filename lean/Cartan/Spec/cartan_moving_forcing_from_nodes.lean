import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex

namespace Cartan.Spec

/-- Proposition 17 and the final unnumbered lemma bound the integrated squared forcing, compact trace and round source gradient on the quarter interval and at the three exceptional physical nodes, with strict room for smoothing. -/
def cartan_moving_forcing_from_nodes : Prop :=
  ∀ (moving : Cartan.MovingData), (StrictMono moving.profile.sites ∧ moving.profile.sites 0 = 0 ∧ moving.profile.sites 30 = 1) → Cartan.angleCeiling moving.profile → Cartan.quarterNodes moving → Cartan.physicalNodes moving → Cartan.integralEnvelope moving → Cartan.derivativeEnvelope moving → Cartan.closedChart moving → ∀ param : ℝ, (param ∈ Set.Icc (0 : ℝ) (1/4) ∨ param ∈ ({3/7,1/3,3/11} : Set ℝ)) → Cartan.Folded.compactForceBounds moving param

end Cartan.Spec
