import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- In each full-dimensional center chart the trace of a gated signed solution satisfies the classical divergence equation of the graph area density, with the zero-graph first variation subtracted at the prescribed time. -/
def physical_schauder_chart_euler_equation : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalSchauderAtlas.ChartEquation patch.chart normal (time : ℝ) (height ∘ patch.chart) (Cartan.PhysicalSchauderAtlas.ball (k + 4) 2)

end Cartan.Spec
