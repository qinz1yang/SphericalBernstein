import Cartan.Defs
import Cartan.Lib.AxialTraceCharts

namespace Cartan.Spec

/-- In an adapted product patch the fixed-direction normal also annihilates all orbit tangents. The trace gains the angular curvature of the fiber sphere, whose dimension times the physical scale is three. -/
def axial_orbit_trace_increment : Prop :=
  ∀ fiberDim : ℕ, 4 ≤ fiberDim + 1 → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (source : Cartan.Round.Patch 5 7), source.At (Cartan.Round.inSpace surface) point → 0 < Cartan.Round.axial point → ∀ (direction : Cartan.Round.Space (fiberDim + 1)) (fiber : Cartan.Round.Patch fiberDim (fiberDim + 1)), fiber.At (Metric.sphere 0 1) direction → let scale := Cartan.Axial.parameter (fiberDim + 1); let product := Cartan.AxialTraceCharts.productPatch scale source fiber; let meridian := Cartan.AxialTraceCharts.meridianPatch scale source direction; product.At (Cartan.Round.inSpace (Cartan.Axial.lift (fiberDim + 1) surface)) (Cartan.Axial.liftPoint scale point direction) → ∀ normal : Cartan.Round.Space 7, let lifted := Cartan.Axial.liftNormal scale normal direction; Cartan.Round.NormalAt meridian lifted → Cartan.Round.NormalAt product lifted ∧ Cartan.Round.mean product.chart product.base lifted = Cartan.Round.mean meridian.chart meridian.base lifted - Cartan.Axial.dilationLength scale (Cartan.Round.axial point) / Cartan.Axial.normalLength scale (Cartan.Round.axial normal) * (3 * Cartan.Round.axial normal / Cartan.Round.axial point)

end Cartan.Spec
