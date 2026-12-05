import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- Given the continuous axial extension, a sufficiently small uniform displacement excludes all buffered hits farther than a prescribed positive width from the base height. The bound holds without any invariance hypothesis on the perturbed graph. -/
def folded_outer_remote_ray_exclusion : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height extended : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → ContinuousOn (Function.uncurry extended) (Set.Ici (0 : ℝ) ×ˢ Cartan.SharpContinuation.labels) → (∀ logq : ℝ, ∀ label ∈ Cartan.SharpContinuation.labels, extended (Real.exp logq) label = height logq label) → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), ∀ width > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedGateNormalChart.SmallJet dim base 0 radius offset → ∀ logq ∈ Cartan.FoldedOuterMeridian.logZone dim cut, ∀ label ∈ Cartan.SharpContinuation.labels, ∀ amount : ℝ, |amount| ≤ 1 / 2 ^ 18 → (Cartan.FoldedOuterMeridian.rayOrbit dim sectionMap logq label amount ∩ Cartan.Round.graph base normal offset).Nonempty → |amount - height logq label| ≤ width

end Cartan.Spec
