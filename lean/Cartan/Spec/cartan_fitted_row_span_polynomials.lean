import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- Each fitted row is polynomial on each left-closed, right-open span of the increasing grid. The last polynomial also gives the specified value at one. -/
def cartan_fitted_row_span_polynomials : Prop :=
  StrictMonoOn (fun index : ℕ => Cartan.clampedKnot 512 (13 + index)) (Set.Iic 512) → ∀ (data : Cartan.MovingData) (param : ℝ) (band : Fin 96), ∃ pieces : ℕ → Polynomial ℝ, (∀ index < 512, ∀ value ∈ Set.Ico (Cartan.clampedKnot 512 (13 + index)) (Cartan.clampedKnot 512 (13 + (index + 1))), (pieces index).eval value = Cartan.Folded.fittedRows data param band value) ∧ (pieces 511).eval 1 = Cartan.Folded.fittedRows data param band 1

end Cartan.Spec
