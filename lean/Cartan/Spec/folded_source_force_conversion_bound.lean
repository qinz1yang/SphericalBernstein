import Cartan.Defs
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- Suppose the buffered tube and cylinder bounds hold and the absolute value of the stripped trace times the square root of the product of the two square coordinates is at most S throughout the open unit square. At every interior fitted source the absolute value of the source multiplier times that same scalar field at the source coordinates is at most 2S. -/
def folded_source_force_conversion_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ scalar : ℝ, (∀ radial angular : ℝ, Cartan.unitSquare radial angular → |Real.sqrt (radial * angular) * Cartan.strippedTrace moving param radial angular| ≤ scalar) → ∀ beta label : ℝ, Cartan.interior beta label → let radial := (Real.sin beta) ^ 2; let angular := (Real.sin (3 * label)) ^ 2; |Cartan.FoldedSourceForceTrace.sourceFactor param (Cartan.compactPoint moving param) beta label * (Real.sqrt (radial * angular) * Cartan.strippedTrace moving param radial angular)| ≤ 2 * scalar

end Cartan.Spec
