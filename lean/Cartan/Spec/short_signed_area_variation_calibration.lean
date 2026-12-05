import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- For signed heights in the open tube and signed tests, the chamber and normalized Hausdorff first variations differ by a single positive factor independent of the height and test. -/
def short_signed_area_variation_calibration : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∃ factor : ℝ, 0 < factor ∧ ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → ∀ test : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center test → Cartan.PhysicalDistanceHomotopy.firstArea k center height test = factor * Cartan.PhysicalSchauderVariation.fullFirstArea k center normal height test

end Cartan.Spec
