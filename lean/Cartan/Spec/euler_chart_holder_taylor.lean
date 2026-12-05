import Cartan.Defs
import Cartan.Lib.EulerHolderTaylor

namespace Cartan.Spec

/-- A single normalized Euler chart operator has uniform order-zero Hölder Taylor bounds on the radius-two ball, given positive mixed-regular density and a short base height. The bounds include a quadratic remainder and Lipschitz variation of the linear derivative. -/
def euler_chart_holder_taylor : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2), Cartan.EulerHolderTaylor.HasRegularDensity patch.chart normal → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, |height point| < 1 / 1024) → Cartan.EulerHolderTaylor.HasTaylorBounds (Cartan.PhysicalSchauderAtlas.ball (k + 4) 2) (fun param : ℝ × strong.Carrier => Cartan.PhysicalEulerAtlas.chartValue patch.chart normal param.1 ((height + strong.rep param.2) ∘ patch.chart)) (time, 0)

end Cartan.Spec
