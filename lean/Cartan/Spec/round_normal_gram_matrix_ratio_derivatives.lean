import Cartan.Defs
import Cartan.Lib.RoundGramVariation

namespace Cartan.Spec

/-- For a positive definite reference matrix, the normalized square root of the deformed determinant has first derivative minus speed times trace. Its second derivative is the index density plus the squared speed-trace product. -/
def round_normal_gram_matrix_ratio_derivatives : Prop :=
  ∀ (dim : ℕ) (gram operator : Cartan.Round.Square dim) (value : ℝ) (slope : Fin dim → ℝ), gram.PosDef → HasDerivAt (Cartan.RoundGramVariation.matrixRatio gram operator value slope) (-(value * operator.trace)) 0 ∧ HasDerivAt (deriv (Cartan.RoundGramVariation.matrixRatio gram operator value slope)) (Cartan.RoundGramVariation.indexDensity gram operator value slope + (value * operator.trace) ^ 2) 0

end Cartan.Spec
