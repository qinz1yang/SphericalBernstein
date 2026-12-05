import Cartan.Defs
import Cartan.Spec.cartan_folded_base_source_coverage

namespace Cartan.Spec

/-- The normalized height, axial vector and ordered eigenspaces of a folded position recover its source, including the binding and walls. -/
def cartan_folded_base_position_injective : Prop :=
  Cartan.Spec.cartan_folded_base_source_coverage → ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∀ base : Cartan.PhysicalTubeTransfer.Parametrization k, Cartan.PhysicalTubeTransfer.Samples (fun beta label => (Cartan.physicalFrame center beta label).1) (fun foot => (base foot).val) → Function.Injective base

end Cartan.Spec
