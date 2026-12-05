import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- Near the binding, a symmetric small physical perturbation of a strictly improved angular surface has a signed angular sheet within the closed height and slope bounds. Its orbit closure agrees with the perturbed image throughout a fixed binding collar, including the binding. -/
def folded_normal_binding_angular_sheet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.SharpContinuation.ImprovedJet param sectionMap height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∃ cut > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → let image := Cartan.Round.graph base normal offset; (Cartan.invariant image ∧ Cartan.sigma '' image = image) → ∃ angle : Cartan.Field ℝ, Cartan.FoldedShortAngularCover.SheetOn dim sectionMap image (Set.Iio (2 * cut)) angle

end Cartan.Spec
