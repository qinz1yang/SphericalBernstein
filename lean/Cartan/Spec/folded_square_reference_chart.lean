import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- The fitted square slice agrees with the logarithmic slice at every positive square below one. It gives regular signed meridians through the walls, vanishing collapsed gaps, and continuous parallel points at the axial face. -/
def folded_square_reference_chart : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data (Cartan.Folded.fittedRows data param)) → Cartan.FoldedSquareTube.FittedChart data param

end Cartan.Spec
