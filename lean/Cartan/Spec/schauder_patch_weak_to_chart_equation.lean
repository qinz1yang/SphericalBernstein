import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- For a twice continuously differentiable density and graph on the open strip, vanishing of all compactly supported weak pairings gives the classical divergence equation throughout the domain. -/
def schauder_patch_weak_to_chart_equation : Prop :=
  ∀ (dim amb : ℕ) (chart : Cartan.Vec dim → Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb) (time : ℝ) (graph : Cartan.Vec dim → ℝ) (domain : Set (Cartan.Vec dim)), IsOpen domain → ContDiffOn ℝ 2 (Cartan.PhysicalSchauderAtlas.density chart normal) (Cartan.PhysicalSchauderVariation.jetStrip domain) → ContDiffOn ℝ 2 graph domain → (∀ point ∈ domain, |graph point| < 1 / 1024) → (∀ test : Cartan.Vec dim → ℝ, ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ domain → Cartan.PhysicalSchauderVariation.chartTestPairing chart normal time graph domain test = 0) → Cartan.PhysicalSchauderAtlas.ChartEquation chart normal time graph domain

end Cartan.Spec
