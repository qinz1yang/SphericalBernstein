import Cartan.Defs
import Cartan.Lib.ContactMeridianPullback
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- Pairing the trace times its unit normal with any fixed velocity gives the same scalar in the logarithmic sample chart and in the source chart at the inverse axial level. -/
def folded_sample_trace_reparametrization : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ time label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let surface := Cartan.ContactMeridianPullback.graph (Cartan.FoldedAngularSpliceAssembly.sample param sectionMap) height; Cartan.ContactMeridianPullback.RegularAt surface (time, label) → ∀ velocity : Cartan.Vec 4, inner ℝ velocity (Cartan.compactNormal surface time label) * (Cartan.physicalGeometry dim surface time label).trace = inner ℝ velocity (Cartan.compactNormal (Cartan.Folded.physicalAngularGraph param sectionMap height) (Cartan.Folded.sectionBeta sectionMap time label) label) * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap height time label

end Cartan.Spec
