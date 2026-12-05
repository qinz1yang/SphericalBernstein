import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- For radially descending cap-preserving rows, six-jet approximation controls both the size and the Lipschitz constant of the parallel-map difference in each square slice. The perturbed label derivative exists through the walls and the collapsed gap values agree there. -/
def folded_square_parallel_perturbation : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → let original := Cartan.Folded.fittedRows data param; Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data original) → Cartan.FoldedSquareTube.FittedChart data param → ∀ tolerance : ℝ, 0 < tolerance → ∃ bound : ℝ, 0 < bound ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedCenterPreparation.SixJetClose original rows bound → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data rows) → Cartan.FoldedSquareTube.StripPerturbation (Cartan.FoldedSquareTube.fittedPoints data param) (Cartan.FoldedCenterPreparation.sliceAtSquare (Cartan.Folded.roundSection data rows)) tolerance

end Cartan.Spec
