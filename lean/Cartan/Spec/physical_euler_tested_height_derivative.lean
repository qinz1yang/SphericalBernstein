import Cartan.Defs
import Cartan.Lib.PhysicalDistanceSchauder

namespace Cartan.Spec

/-- Differentiating a local tested first-variation identity along a height line identifies the height block of the Fréchet derivative with the physical Hessian. -/
def physical_euler_tested_height_derivative : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k) (strong : Cartan.PhysicalDistanceSchauder.TraceSpace k center 2) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (residual : ℝ × strong.Carrier → target.Carrier), DifferentiableAt ℝ residual (time, 0) → Filter.Eventually (fun point : ℝ × strong.Carrier => Cartan.PhysicalDistanceSchauder.RepresentsEulerValue k center point.1 (height + strong.rep point.2) (target.rep (residual point))) (nhds (time, 0)) → Cartan.PhysicalDistanceSchauder.RepresentsHessian height strong target ((fderiv ℝ residual (time, 0)).comp (ContinuousLinearMap.inr ℝ ℝ strong.Carrier))

end Cartan.Spec
