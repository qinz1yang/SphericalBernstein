import Cartan.Defs
import Cartan.Lib.FoldedCenterTraceMass
import Cartan.Spec.folded_dilated_center_trace_conversion
import Cartan.Spec.folded_compact_force_stripped_cofactor

namespace Cartan.Spec

/-- Given the radius-trace conversion and the stripped cofactor identity, substituting the two squared sine coordinates in the fitted source majorant gives exactly the nonnegative forcing integral. -/
def folded_fitted_source_power_square_integral : Prop :=
  Cartan.Spec.folded_dilated_center_trace_conversion → Cartan.Spec.folded_compact_force_stripped_cofactor → ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterTraceMass.sourcePower dim (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) = Cartan.forcingEnergy moving param

end Cartan.Spec
