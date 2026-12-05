import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- Above any positive nonaxial radius, a symmetric small physical perturbation has a signed angular sheet satisfying the closed bounds and representing its full image there. The compact part includes the orbit walls and the axial face. -/
def folded_normal_outer_angular_sheet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.SharpContinuation.ImprovedJet param sectionMap height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → let image := Cartan.Round.graph base normal offset; (Cartan.invariant image ∧ Cartan.sigma '' image = image) → ∃ angle : Cartan.Field ℝ, Cartan.FoldedShortAngularCover.SheetOn dim sectionMap image (Set.Ioi cut) angle

end Cartan.Spec
