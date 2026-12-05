import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- At zero height the magnitude of the signed speed density equals the physical nonaxial radius. The unit sign records the orientation of the source cofactor. -/
def folded_center_speed_radius_calibration : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ logq label : ℝ, label ∈ Set.Ioo 0 (Real.pi / 6) → ∃ orientation : ℝ, |orientation| = 1 ∧ Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap 0 logq label = orientation * Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label 0

end Cartan.Spec
