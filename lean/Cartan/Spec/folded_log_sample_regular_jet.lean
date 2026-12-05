import Cartan.Defs
import Cartan.Lib.ContactMeridianPullback
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- On the interior height gate the sample is twice differentiable in position and angle, its graph is a regular spherical meridian in logarithmic coordinates, and its angle velocity is tangent to the sphere. -/
def folded_log_sample_regular_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ time label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |height time label| ≤ 1 / 2 ^ 23 → let sample := Cartan.FoldedAngularSpliceAssembly.sample param sectionMap; let surface := Cartan.ContactMeridianPullback.graph sample height; ContDiffAt ℝ 2 (fun input : (ℝ × ℝ) × ℝ => sample input.1.1 input.1.2 input.2) ((time, label), height time label) ∧ Cartan.ContactMeridianPullback.RegularAt surface (time, label) ∧ inner ℝ (deriv (sample time label) (height time label)) (surface time label) = 0

end Cartan.Spec
