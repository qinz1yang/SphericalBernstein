import Cartan.Defs
import Cartan.Lib.EulerHolderTaylor

namespace Cartan.Spec

/-- Affine pullback with the supported patch cutoff transfers order-zero Hölder Taylor bounds to the whole ambient space. The finite sum gives the same bounds for the explicit Euler field. -/
def euler_patch_holder_taylor : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (atlas : Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2), (∀ index, Cartan.EulerHolderTaylor.HasTaylorBounds (Cartan.PhysicalSchauderAtlas.ball (k + 4) 2) (fun param : ℝ × strong.Carrier => Cartan.PhysicalEulerAtlas.chartValue (atlas.patch index).chart normal param.1 ((height + strong.rep param.2) ∘ (atlas.patch index).chart)) (time, 0)) → Cartan.EulerHolderTaylor.HasTaylorBounds Set.univ (fun param : ℝ × strong.Carrier => Cartan.PhysicalEulerAtlas.field atlas normal param.1 (height + strong.rep param.2)) (time, 0)

end Cartan.Spec
