import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- The signed tube gives a compact center with finitely many embedded ball charts. Their unit balls cover the center and the full ray differential is injective on the larger coordinate balls throughout the open tube. -/
def physical_slope_ball_atlas : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → IsCompact (Cartan.PhysicalSlopeCharts.Carrier k center) ∧ ∃ (count : ℕ) (charts : Fin count → Cartan.PhysicalSlopeCharts.BallChart (k + 4) (k + 6) (Cartan.PhysicalSlopeCharts.Carrier k center)), (∀ index, Cartan.PhysicalSlopeCharts.RegularRay (charts index).param (normal ∘ (charts index).param)) ∧ ∀ point ∈ Cartan.PhysicalSlopeCharts.Carrier k center, ∃ index, point ∈ (charts index).param '' Metric.ball 0 1

end Cartan.Spec
