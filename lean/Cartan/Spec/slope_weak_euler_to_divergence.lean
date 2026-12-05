import Cartan.Defs
import Cartan.Lib.PhysicalSlopeAreaTesting

namespace Cartan.Spec

/-- For a twice continuously differentiable density and trace, vanishing of the local test pairings gives the pointwise Euler equation with the specified calibrated flux and source. -/
def slope_weak_euler_to_divergence : Prop :=
  ∀ (dim amb : ℕ) (param field : Cartan.Vec dim → Cartan.Vec amb), ContDiffOn ℝ 2 (Cartan.PhysicalSlopeCharts.density param field) (Cartan.PhysicalSlopeAreaTesting.jetStrip dim) → ∀ (time : ℝ) (trace : Cartan.Vec dim → ℝ), ContDiffOn ℝ 2 trace (Metric.ball (0 : Cartan.Vec dim) 4) → (∀ base ∈ Metric.ball (0 : Cartan.Vec dim) 4, |trace base| < 1 / 1024) → (∀ test : Cartan.Vec dim → ℝ, ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ Metric.ball (0 : Cartan.Vec dim) 3 → Cartan.PhysicalSlopeAreaTesting.chartPairing param field time trace test = 0) → ∀ base ∈ Metric.ball (0 : Cartan.Vec dim) 3, Cartan.DivergenceJets.divergence (Cartan.PhysicalSlopeCharts.flux param field time) trace base = Cartan.PhysicalSlopeCharts.source param field time (Cartan.DivergenceJets.firstJet trace base)

end Cartan.Spec
