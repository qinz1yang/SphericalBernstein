import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- On a compact height and slope range, the graph Gram determinant on finitely many transverse ray charts gives a common positive lower ellipticity bound, a bound on the flux derivative and a bound on the source, uniform in time. -/
def tube_gram_flux_compact_ellipticity : Prop :=
  ∀ (dim amb count : ℕ) (params fields : Fin count → Cartan.Vec dim → Cartan.Vec amb), (∀ index, ContDiffOn ℝ 4 (params index) (Metric.ball 0 4)) → (∀ index, Cartan.PhysicalSlopeCharts.RegularRay (params index) (fields index)) → ∀ heightBound slopeBound : ℝ, 0 ≤ heightBound → heightBound < 1 / 1024 → 0 ≤ slopeBound → ∃ lower cap : ℝ, 0 < lower ∧ 0 ≤ cap ∧ ∀ (index : Fin count) (time : Set.Icc (0 : ℝ) 1), Cartan.PhysicalSlopeCharts.BoundsOnBox heightBound slopeBound lower cap (Cartan.PhysicalSlopeCharts.flux (params index) (fields index) time) (Cartan.PhysicalSlopeCharts.source (params index) (fields index) time)

end Cartan.Spec
