import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- The invariant stretch and turn formula defines a smooth sphere map agreeing with the position part of every closed ordered sample. -/
def cartan_folded_base_smooth_position : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∃ base : Cartan.PhysicalTubeTransfer.Parametrization k, ContMDiff (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (k + 5))) ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) base ∧ Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).1) (fun foot => (base foot).val)

end Cartan.Spec
