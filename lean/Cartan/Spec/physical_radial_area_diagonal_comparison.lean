import Cartan.Defs
import Cartan.Lib.PhysicalRadialArea

namespace Cartan.Spec

/-- Averaging the gated fiber estimate in scale and integrating over the chamber bounds the diagonal error by one 256th of the sum of gradient and potential energies. -/
def physical_radial_area_diagonal_comparison : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → Cartan.PhysicalDistanceMassForms.HasFiberEstimates (k + 4) → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → ∀ test : Cartan.PhysicalDistanceMassForms.SignedHeight k center, (∃ bound : ℝ, ∀ beta label, Cartan.interior beta label → ‖model.jet center test.val beta label‖ ≤ bound) → Cartan.PhysicalRadialArea.ChamberIntegrable k center (Cartan.PhysicalRadialArea.meanField model height test test) → |Cartan.PhysicalRadialArea.meanPair model height test test - (Cartan.PhysicalDistanceMassForms.gradientEnergy test - Cartan.PhysicalDistanceMassForms.potentialEnergy test)| ≤ (Cartan.PhysicalDistanceMassForms.gradientEnergy test + Cartan.PhysicalDistanceMassForms.potentialEnergy test) / 256

end Cartan.Spec
