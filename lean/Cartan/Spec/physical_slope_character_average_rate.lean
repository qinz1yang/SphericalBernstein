import Cartan.Defs
import Cartan.Lib.PhysicalSlopeAreaTesting

namespace Cartan.Spec

/-- Every ambient C2 test has a single signed C2 replacement with the same Hausdorff area derivative at every short signed graph. -/
def physical_slope_character_average_rate : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ test : Cartan.PhysicalDistanceHomotopy.Height k, ContDiff ℝ 2 test → ∃ projected : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center projected ∧ ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ point ∈ Cartan.PhysicalSlopeCharts.Carrier k center, |height point| < 1 / 1024) → Cartan.PhysicalSlopeAreaTesting.areaRate k center normal height test = Cartan.PhysicalSlopeAreaTesting.areaRate k center normal height projected

end Cartan.Spec
