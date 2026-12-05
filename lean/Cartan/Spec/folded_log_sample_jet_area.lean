import Cartan.Defs
import Cartan.Lib.ContactMeridianPullback
import Cartan.Lib.FoldedContactNormalVariation
import Cartan.Lib.PhysicalMeridianEulerEquation

namespace Cartan.Spec

/-- For each free height and pair of slopes in the open label chamber, the orbit-weighted meridian area in logarithmic coordinates equals contact density times the fifth power of the square root of the dilation parameter. -/
def folded_log_sample_jet_area : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ time label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ angle slopeTime slopeLabel : ℝ, Cartan.PhysicalMeridianEulerEquation.meridianArea dim (Cartan.ContactMeridianPullback.tubeJet (Cartan.FoldedAngularSpliceAssembly.sample param sectionMap) time label angle slopeTime slopeLabel) = (Real.sqrt param) ^ 5 * Cartan.contactDensity (Cartan.Folded.sectionSlice sectionMap) param time label angle slopeTime slopeLabel

end Cartan.Spec
