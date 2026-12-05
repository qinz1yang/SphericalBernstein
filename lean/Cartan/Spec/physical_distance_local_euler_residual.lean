import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- In signed Hölder coordinates the continuously differentiable residual pairs with every signed test as the first area variation minus the parameter forcing. Its zeros are precisely the weak solutions near the base, and its height derivative represents the physical area Hessian. -/
def physical_distance_local_euler_residual : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceSchauder.HasHolderTrace k center 2 height → ∀ (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0), ∃ residual : ℝ × strong.Carrier → target.Carrier, ContDiffAt ℝ 1 residual ((time : ℝ), 0) ∧ residual ((time : ℝ), 0) = 0 ∧ (Filter.Eventually (fun point : ℝ × strong.Carrier => Cartan.PhysicalDistanceSchauder.RepresentsEulerValue k center point.1 (height + strong.rep point.2) (target.rep (residual point)) ∧ (residual point = 0 ↔ Cartan.PhysicalDistanceHomotopy.Solves k center point.1 (height + strong.rep point.2))) (nhds ((time : ℝ), 0))) ∧ Cartan.PhysicalDistanceSchauder.RepresentsHessian height strong target ((fderiv ℝ residual ((time : ℝ), 0)).comp (ContinuousLinearMap.inr ℝ ℝ strong.Carrier))

end Cartan.Spec
