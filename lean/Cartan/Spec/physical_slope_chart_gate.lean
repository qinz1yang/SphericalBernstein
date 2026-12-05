import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- The chamber gate confines every signed trace to the fixed height strip and gives one bound for all coordinate gradients in a finite family of center charts, including at singular orbits. -/
def physical_slope_chart_gate : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (count : ℕ) (charts : Fin count → Cartan.PhysicalSlopeCharts.BallChart (k + 4) (k + 6) (Cartan.PhysicalSlopeCharts.Carrier k center)), (∀ index, Cartan.PhysicalSlopeCharts.RegularRay (charts index).param (normal ∘ (charts index).param)) → ∃ slopeBound : ℝ, 0 ≤ slopeBound ∧ ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → ∀ index, ContDiffOn ℝ 2 (height ∘ (charts index).param) (Metric.ball 0 3) ∧ Cartan.PhysicalSlopeCharts.TraceInBox (1 / 320000) slopeBound (height ∘ (charts index).param)

end Cartan.Spec
