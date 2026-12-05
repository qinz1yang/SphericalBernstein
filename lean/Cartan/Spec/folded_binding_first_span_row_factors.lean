import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- On the first half-span, each exact capped row is its prescribed power of the native variable times a polynomial. Bands five and higher can take the zero quotient. -/
def folded_binding_first_span_row_factors : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → ∃ quotient : Fin 96 → Polynomial ℝ, ∀ band : Fin 96, ∀ value ∈ Set.Icc (0 : ℝ) (Cartan.clampedKnot 512 14 / 2), rows band value = value ^ (3 * band.val) * (quotient band).eval value

end Cartan.Spec
