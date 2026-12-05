import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- Along a signed test line through a height in the open tube, all sufficiently small real steps give signed twice continuously differentiable heights in the same tube. -/
def physical_open_tube_signed_line : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height test : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → Cartan.PhysicalDistanceHomotopy.SignedC2 k center test → Filter.Eventually (fun step : ℝ => Cartan.PhysicalDistanceHomotopy.SignedC2 k center (height + step • test) ∧ Cartan.PhysicalSchauderVariation.inTube k center (height + step • test)) (nhds (0 : ℝ))

end Cartan.Spec
