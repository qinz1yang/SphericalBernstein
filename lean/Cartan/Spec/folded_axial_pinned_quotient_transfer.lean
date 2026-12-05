import Cartan.Defs
import Cartan.Lib.FoldedAxialTraceWindow

namespace Cartan.Spec

/-- For coefficients vanishing at the wall, angular derivative errors and the fitted density lower bound control the quotient of the amplitude derivative by the center density. Integration in amplitude bounds the increment error by one quarter of the absolute amplitude. -/
def folded_axial_pinned_quotient_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ left : ℝ, left < Real.log (3 / 8) → ∀ bound : ℝ, 0 ≤ bound → ∃ error : ℝ, 0 < error ∧ ∀ points : Cartan.Field (Cartan.Vec 3), let reference := Cartan.angularSlice moving param; Cartan.FoldedAxialTraceWindow.VanishesAtWall reference param → Cartan.FoldedAxialTraceWindow.VanishesAtWall points param → Cartan.FoldedAxialTraceWindow.AngularControl reference points param left bound error → ∀ logq ∈ Cartan.FoldedAxialTraceWindow.times left, ∀ label, Cartan.FoldedAxialBarrierContact.regular logq label → ∀ amp : ℝ, |amp| ≤ 1 / 2 ^ 20 → |Cartan.FoldedAxialTraceWindow.increment points param logq label amp - Cartan.FoldedAxialTraceWindow.increment reference param logq label amp| ≤ |amp| / 4

end Cartan.Spec
