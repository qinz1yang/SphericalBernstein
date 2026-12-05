import Cartan.Defs
import Cartan.Lib.FoldedSquareParallelJets

namespace Cartan.Spec

/-- Both end regions of the target square have identically zero parallel error and differential, uniformly for all descending cap-preserving rows. The label derivative exists through each wall, including on the axial face. -/
def folded_square_parallel_exact_caps : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), let original := Cartan.Folded.fittedRows data param; Cartan.Folded.BufferedTube data param → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data original) → Cartan.FoldedSquareTube.FittedChart data param → ∃ low high : ℝ, 0 < low ∧ low < high ∧ high < 1 ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data rows) → ∀ square ∈ Set.Ico (0 : ℝ) 1, square ∉ Set.Icc low high → ∀ pair ∈ Cartan.FoldedSquareTube.rectangle, Cartan.FoldedSquareParallelJets.StripJetAt (Cartan.FoldedSquareTube.fittedPoints data param) (Cartan.FoldedCenterPreparation.sliceAtSquare (Cartan.Folded.roundSection data rows)) square pair 0

end Cartan.Spec
