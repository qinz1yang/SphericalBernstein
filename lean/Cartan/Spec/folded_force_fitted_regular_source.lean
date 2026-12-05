import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- At a regular fitted slice the two inverse latitudes agree and give an interior square sample. The compact section there has two continuous derivatives, unit length, a nonzero exterior normal, and nonvanishing axial coordinate and matrix gaps. -/
def folded_force_fitted_regular_source : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube moving param → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let beta := Cartan.sourceBeta moving param logq label; let points := Cartan.compactPoint moving param; Cartan.Folded.sectionBeta (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) logq label = beta ∧ Cartan.interior beta label ∧ Cartan.unitSquare (Real.sin beta ^ 2) (Real.sin (3 * label) ^ 2) ∧ ContDiffAt ℝ 2 (Function.uncurry points) (beta, label) ∧ ‖points beta label‖ = 1 ∧ Cartan.compactNormal points beta label ≠ 0 ∧ points beta label 2 ≠ 0 ∧ ∀ index : Fin 3, Cartan.gap (points beta label).ofLp index ≠ 0

end Cartan.Spec
