import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- At a regular chamber point, the Euler trace of a smooth graph equals its physical trace times its signed normal velocity for unit height variation, weighted by graph density relative to the contact reference density. -/
def folded_contact_euler_normal_speed : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23 → Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param height logq label = Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap height logq label * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap height logq label

end Cartan.Spec
