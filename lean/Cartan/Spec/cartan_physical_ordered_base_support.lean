import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- On the closed signed ordered section, every nonzero base chord has twice its absolute normal component strictly below 49 times its squared length. This follows from the four alternatives in the pair check and the intrinsic short-geodesic estimate. -/
def cartan_physical_ordered_base_support : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → Cartan.baseChord k center → Cartan.PhysicalTubeTransfer.BaseFrame k center base baseNormal → Cartan.PhysicalTubeTransfer.OrderedSupport center

end Cartan.Spec
