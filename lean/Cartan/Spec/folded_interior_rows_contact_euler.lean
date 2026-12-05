import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- For smooth rows and a buffered section, the Euler trace on the open chamber is the source-coordinate physical trace times the signed normal speed density of the height variation. -/
def folded_interior_rows_contact_euler : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ logq label : ℝ, label ∈ Set.Ioo 0 (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23 → Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param height logq label = Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap height logq label * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap height logq label

end Cartan.Spec
