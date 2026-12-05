import Cartan.Defs
import Cartan.Lib.PhysicalSlopeAreaTesting

namespace Cartan.Spec

/-- The graph area density of a transverse ray chart is twice continuously differentiable on the whole open short-height jet strip, at arbitrary slope. -/
def regular_ray_gram_density_c2 : Prop :=
  ∀ (dim amb : ℕ) (param field : Cartan.Vec dim → Cartan.Vec amb), ContDiffOn ℝ 4 param (Metric.ball (0 : Cartan.Vec dim) 4) → Cartan.PhysicalSlopeCharts.RegularRay param field → ContDiffOn ℝ 2 (Cartan.PhysicalSlopeCharts.density param field) (Cartan.PhysicalSlopeAreaTesting.jetStrip dim)

end Cartan.Spec
