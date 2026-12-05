import Cartan.Defs
import Cartan.Lib.AxialTraceCharts

namespace Cartan.Spec

/-- At positive source height, a sphere patch through the given direction combines with the prescribed source patch to parametrize a relatively open neighborhood in the lifted set. -/
def axial_interior_product_patch : Prop :=
  ∀ fiberDim : ℕ, 4 ≤ fiberDim + 1 → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7), 0 < Cartan.Round.axial point → ∀ source : Cartan.Round.Patch 5 7, source.At (Cartan.Round.inSpace surface) point → ∀ direction : Cartan.Round.Space (fiberDim + 1), ‖direction‖ = 1 → ∃ fiber : Cartan.Round.Patch fiberDim (fiberDim + 1), fiber.At (Metric.sphere 0 1) direction ∧ (Cartan.AxialTraceCharts.productPatch (Cartan.Axial.parameter (fiberDim + 1)) source fiber).At (Cartan.Round.inSpace (Cartan.Axial.lift (fiberDim + 1) surface)) (Cartan.Axial.liftPoint (Cartan.Axial.parameter (fiberDim + 1)) point direction)

end Cartan.Spec
