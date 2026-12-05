import Cartan.Defs
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- At each interior fitted source, the absolute value of the radius-weighted physical trace equals the absolute value of the source multiplier times the geometric compact force. The multiplier is the compact nonaxial radius divided by the length of the transformed normal. -/
def folded_dilated_center_trace_conversion : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ beta label : ℝ, Cartan.interior beta label → let fitted := Cartan.compactPoint moving param; |Cartan.FoldedSourceForceTrace.radiusTrace dim param fitted beta label| = |Cartan.FoldedSourceForceTrace.sourceFactor param fitted beta label * Cartan.FoldedSourceForceTrace.compactForce param fitted beta label|

end Cartan.Spec
