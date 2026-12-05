import Cartan.Defs
import Cartan.Lib.FoldedSquareParallelJets

namespace Cartan.Spec

/-- On any compact interval of interior target squares, fixed source radii strictly bracket the unique inverse for the fitted section and every descending cap-preserving section, also in neighborhoods through the walls. The fitted source chart is twice differentiable with continuous derivatives, strictly transverse in the radial variable, and has nonzero nonaxial part on the closed source strip. -/
def folded_square_interior_root_brackets : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), let original := Cartan.Folded.fittedRows data param; let reference := Cartan.Folded.roundSection data original; Cartan.Folded.BufferedTube data param → Cartan.FoldedSquareTube.RadialDescent reference → ∀ low high : ℝ, 0 < low → low < high → high < 1 → ∃ left right : ℝ, 0 < left ∧ left < right ∧ right < 1 ∧ Cartan.FoldedSquareParallelJets.RegularSource reference (Set.Icc left right) ∧ Cartan.FoldedSquareParallelJets.InteriorRoots reference (Set.Icc low high) left right ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedSquareTube.RadialDescent (Cartan.Folded.roundSection data rows) → Cartan.FoldedSquareParallelJets.InteriorRoots (Cartan.Folded.roundSection data rows) (Set.Icc low high) left right

end Cartan.Spec
