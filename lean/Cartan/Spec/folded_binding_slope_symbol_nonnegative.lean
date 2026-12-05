import Cartan.Defs
import Cartan.Lib.FoldedBindingContactGerms

namespace Cartan.Spec

/-- The divided area integrand has nonnegative second derivative along every affine slope line. At the focal label the same inequality follows by continuity of its second derivatives. -/
def folded_binding_slope_symbol_nonnegative : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → ∀ logq label value : ℝ, label ∈ Set.Ioc 0 (Real.pi / 6) → |value| < 1 / 2 ^ 18 → let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); Cartan.FoldedBindingContactGerms.RegularAt points param logq label value → Cartan.FoldedBindingContactGerms.NonnegativeSlopeHessianAt points param logq label value

end Cartan.Spec
