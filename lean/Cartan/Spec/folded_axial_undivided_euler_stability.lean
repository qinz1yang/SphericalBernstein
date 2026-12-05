import Cartan.Defs
import Cartan.Lib.FoldedAxialTraceWindow

namespace Cartan.Spec

/-- The angular derivatives of the center density and the amplitude derivative of the undivided Euler numerator are uniformly stable under meridian four-jet perturbations. The fitted derivative bound is fixed before the error is chosen. -/
def folded_axial_undivided_euler_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ left : ℝ, left < Real.log (3 / 8) → let reference := Cartan.angularSlice moving param; ∃ bound : ℝ, 0 ≤ bound ∧ ∀ error : ℝ, 0 < error → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ points : Cartan.Field (Cartan.Vec 3), Cartan.FoldedAxialTraceWindow.FourJets reference points left tolerance → Cartan.FoldedAxialTraceWindow.AngularControl reference points param left bound error

end Cartan.Spec
