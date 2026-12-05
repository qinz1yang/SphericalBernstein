import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- The fitted axial coordinate has its prescribed endpoints, positive interior and strict squared radial descent on the closed chamber. These properties persist for all sufficiently close cap-preserving rows. -/
def folded_square_radial_stability : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → let original := Cartan.Folded.fittedRows data param; Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data original) ∧ ∃ bound : ℝ, 0 < bound ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedCenterPreparation.SixJetClose original rows bound → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data rows)

end Cartan.Spec
