import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- At each simple interior break, neighboring polynomial pieces of a fitted row differ by a scalar multiple of the thirteenth power of the displacement from the break. -/
def cartan_fitted_row_knot_divisibility : Prop :=
  StrictMonoOn (fun index : ℕ => Cartan.clampedKnot 512 (13 + index)) (Set.Iic 512) → ∀ (data : Cartan.MovingData) (param : ℝ) (band : Fin 96) (pieces : ℕ → Polynomial ℝ), (∀ index < 512, ∀ value ∈ Set.Ico (Cartan.clampedKnot 512 (13 + index)) (Cartan.clampedKnot 512 (13 + (index + 1))), (pieces index).eval value = Cartan.Folded.fittedRows data param band value) → ∀ index : Fin 511, ∃ coefficient : ℝ, pieces (index.val + 1) - pieces index.val = Polynomial.C coefficient * (Polynomial.X - Polynomial.C (Cartan.clampedKnot 512 (14 + index.val))) ^ 13

end Cartan.Spec
