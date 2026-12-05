import Cartan.Defs
import Cartan.Lib.FoldedGateHeightLimits

namespace Cartan.Spec

/-- In the open positive chamber, smooth convergence of physical sheets upgrades the identified height to a smooth function. Both coordinate first derivatives and all four second derivatives converge there. -/
def folded_gate_sheet_chamber_two_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows), let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (heights : ℕ → Cartan.Field ℝ) (height : Cartan.Field ℝ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim), (∀ index, Cartan.FoldedGateHeightLimits.SignedContinuous (heights index)) → (∀ index, Cartan.SharpContinuation.ChamberSmooth (heights index)) → (∀ index, Cartan.SharpContinuation.ClosedJet param sectionMap (heights index)) → (∀ index, Cartan.SharpContinuation.graphRange dim sectionMap (heights index) = (surfaces index : Set (Cartan.Sphere (dim + 5)))) → Cartan.FoldedGateSheetLimits.SmoothSheetLimit surfaces limit → Cartan.FoldedGateHeightLimits.SignedContinuous height → Cartan.FoldedGateHeightLimits.StripLimit heights height → Cartan.SharpContinuation.graphRange dim sectionMap height = (limit : Set (Cartan.Sphere (dim + 5))) → Cartan.SharpContinuation.ChamberSmooth height ∧ Cartan.FoldedGateHeightLimits.ChamberTwoJetLimit heights height

end Cartan.Spec
