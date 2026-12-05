import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- Factor the chamber contact density into the weighted center mass and the explicit parallel fiber density in the two normalized slope components wherever the four parallel stretches are positive. -/
def folded_chamber_contact_fiber_identity : Prop :=
  ∀ (param : ℝ) (points : Cartan.Field (Cartan.Vec 3)), 0 < param → Cartan.FoldedChamberHessianFiber.Regular points → Cartan.FoldedChamberHessianFiber.HasFiberDensity param points

end Cartan.Spec
