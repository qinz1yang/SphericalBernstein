import Cartan.Defs
import Cartan.Lib.FoldedGateAxialSpeedSamples

namespace Cartan.Spec

/-- A chamber-smooth scalar that is Lipschitz in radius and signed label has bounded value and bounded center dual-gradient norm on the nonpositive log-radius half-cylinder. -/
def folded_axial_radius_lipschitz_jet_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ angular : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth angular → ∀ constant : NNReal, LipschitzOnWith constant (fun site : ℝ × ℝ => angular (Real.log site.1) site.2) Cartan.FoldedGateAxialSpeedSamples.radiusBox → ∃ bound : ℝ, Cartan.FoldedGateSpeedTransfer.JetBoundOn param sectionMap angular (Set.Iic (0 : ℝ)) bound

end Cartan.Spec
