import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- The two checked tails of the minus form cost at most the left boundary trace at the certified cut. The full form divided by three dominates the window integral minus that trace. -/
def cartan_cylinder_minus_tail_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (param upper : ℝ), 0 ≤ param → param ≤ upper → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → Cartan.tailTests moving param upper → ∀ test : Cartan.Folded.chamberTests, Cartan.MovingWindowForms.windowMinus moving param upper test ≤ Cartan.Folded.shiftedIntegral moving param (-1/256) test / 3

end Cartan.Spec
