import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- The signed chamber first variation gives the pointwise divergence equation for the trace in every full center chart, with flux and source obtained from the same graph area density at the trace and at zero. -/
def physical_slope_chart_variation : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ chart : Cartan.PhysicalSlopeCharts.BallChart (k + 4) (k + 6) (Cartan.PhysicalSlopeCharts.Carrier k center), Cartan.PhysicalSlopeCharts.RegularRay chart.param (normal ∘ chart.param) → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → ∀ base ∈ Metric.ball (0 : Cartan.Vec (k + 4)) 3, Cartan.DivergenceJets.divergence (Cartan.PhysicalSlopeCharts.flux chart.param (normal ∘ chart.param) time) (height ∘ chart.param) base = Cartan.PhysicalSlopeCharts.source chart.param (normal ∘ chart.param) time (Cartan.DivergenceJets.firstJet (height ∘ chart.param) base)

end Cartan.Spec
