import Cartan.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Cartan.Spec

/-- If a matrix sends a coefficient vector to a slope vector, the determinant of its scaled rank-one update is the original determinant times the explicit scalar factor. -/
def axial_rank_one_metric_determinant : Prop :=
  ∀ (size : ℕ) (gram : Matrix (Fin size) (Fin size) ℝ) (slope coeff : Fin size → ℝ), gram.mulVec coeff = slope → ∀ factor correction : ℝ, Matrix.det (fun row col => factor * (gram row col + correction * slope row * slope col)) = (factor ^ size * (1 + correction * dotProduct slope coeff)) * gram.det

end Cartan.Spec
