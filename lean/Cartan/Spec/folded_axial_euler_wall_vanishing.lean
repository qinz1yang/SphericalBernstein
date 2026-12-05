import Cartan.Defs
import Cartan.Lib.FoldedAxialTraceWindow

namespace Cartan.Spec

/-- Focal reflection makes the center density and the amplitude derivative of the undivided axial Euler numerator vanish at the focal label for both sections. -/
def folded_axial_euler_wall_vanishing : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), Cartan.FoldedAxialTraceWindow.VanishesAtWall (Cartan.angularSlice moving param) param ∧ Cartan.FoldedAxialTraceWindow.VanishesAtWall (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param

end Cartan.Spec
