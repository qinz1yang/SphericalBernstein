import Cartan.Defs
import Cartan.Lib.PhysicalEulerAtlas

namespace Cartan.Spec

/-- If the explicit Euler field is signed near a short base with an order-two Hölder trace, it has a continuously differentiable local realization in any order-zero trace space. -/
def physical_euler_atlas_holder_lift : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (atlas : Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0), Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, |height point| < 1 / 1024) → Filter.Eventually (fun point : ℝ × strong.Carrier => Cartan.PhysicalDistanceSchauder.SignedTrace k center (Cartan.PhysicalEulerAtlas.field atlas normal point.1 (height + strong.rep point.2))) (nhds (time, 0)) → ∃ residual : ℝ × strong.Carrier → target.Carrier, ContDiffAt ℝ 1 residual (time, 0) ∧ Filter.Eventually (fun point : ℝ × strong.Carrier => Set.EqOn (target.rep (residual point)) (Cartan.PhysicalEulerAtlas.field atlas normal point.1 (height + strong.rep point.2)) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (nhds (time, 0))

end Cartan.Spec
