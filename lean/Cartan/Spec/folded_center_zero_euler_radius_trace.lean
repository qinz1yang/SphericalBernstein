import Cartan.Defs
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- At zero graph height on a buffered smooth section, the radial inverse gives an interior source point. The normalized Euler trace there equals the physical mean curvature trace times the physical nonaxial radius in absolute value. -/
def folded_center_zero_euler_radius_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let beta := Cartan.Folded.sectionBeta sectionMap logq label; Cartan.interior beta label ∧ |Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param 0 logq label| = |Cartan.FoldedSourceForceTrace.radiusTrace dim param sectionMap beta label|

end Cartan.Spec
