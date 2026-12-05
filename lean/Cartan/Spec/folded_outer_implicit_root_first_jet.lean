import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- A nearby buffered readout on a short rotation-invariant graph is continuous on closed labels and smooth in the positive chamber. Its two first derivatives in exp(logq) and label coordinates are uniformly close to those of the original height in that chamber. -/
def folded_outer_implicit_root_first_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), Cartan.FoldedOuterMeridian.Transverse dim sectionMap normal height cut → ∀ tolerance > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → let image := Cartan.Round.graph base normal offset; Cartan.invariant image → ∀ angle : Cartan.Field ℝ, Cartan.FoldedOuterMeridian.Reads dim sectionMap image cut angle → Cartan.FoldedOuterMeridian.ValueClose dim cut radius angle height → ContinuousOn (Function.uncurry angle) (Set.prod (Cartan.FoldedOuterMeridian.logZone dim cut) Cartan.SharpContinuation.labels) ∧ ContDiffOn ℝ Cartan.Round.smoothOrder (Function.uncurry angle) (Set.prod (Cartan.FoldedOuterMeridian.logZone dim cut) (Set.Ioo (0 : ℝ) (Real.pi / 6))) ∧ Cartan.FoldedOuterMeridian.ScaledFirstClose dim cut tolerance angle height

end Cartan.Spec
