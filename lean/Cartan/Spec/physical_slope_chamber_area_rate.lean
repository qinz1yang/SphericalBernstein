import Cartan.Defs
import Cartan.Lib.PhysicalSlopeAreaTesting

namespace Cartan.Spec

/-- A single positive factor converts the Hausdorff area derivative to the calibrated chamber derivative for every signed short graph and signed test. -/
def physical_slope_chamber_area_rate : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∃ factor : ℝ, 0 < factor ∧ ∀ (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ point ∈ Cartan.PhysicalSlopeCharts.Carrier k center, |height point| < 1 / 1024) → ∀ test : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center test → Cartan.PhysicalDistanceHomotopy.firstArea k center height test = factor * Cartan.PhysicalSlopeAreaTesting.areaRate k center normal height test

end Cartan.Spec
