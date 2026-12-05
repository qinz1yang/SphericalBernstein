import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- On a buffered height ray, multiplying the signed speed density at zero by the four signed parallel stretches gives the signed speed density of the graph. The two slope terms drop out of the swept determinant. -/
def folded_contact_speed_stretch_ratio : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ logq label : ℝ, label ∈ Set.Ioo 0 (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23 → Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap height logq label = Cartan.FoldedAngularSpliceAssembly.ratio param sectionMap logq label (height logq label) * Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap 0 logq label

end Cartan.Spec
