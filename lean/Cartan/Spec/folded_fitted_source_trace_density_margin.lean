import Cartan.Defs
import Cartan.Lib.FoldedBindingSourceLoad

namespace Cartan.Spec

/-- On the fitted source meridian, the physical trace times the physical nonaxial radius has a uniform bound strictly below two to the minus thirty. -/
def folded_fitted_source_trace_density_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∃ bound : ℝ, bound < 1 / 2 ^ 30 ∧ ∀ beta label, Cartan.interior beta label → |Cartan.FoldedBindingSourceLoad.density dim (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) beta label| ≤ bound

end Cartan.Spec
