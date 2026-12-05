import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- Given the continuous axial extension and uniform transversality, each ray has a unique hit among buffered angles within a common positive width of its old height. The width can be chosen within any prescribed tolerance, and one first-jet bound works at every site. -/
def folded_outer_nearby_ray_root : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height extended : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → ContinuousOn (Function.uncurry extended) (Set.Ici (0 : ℝ) ×ˢ Cartan.SharpContinuation.labels) → (∀ logq : ℝ, ∀ label ∈ Cartan.SharpContinuation.labels, extended (Real.exp logq) label = height logq label) → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), Cartan.FoldedOuterMeridian.Transverse dim sectionMap normal height cut → ∀ tolerance > (0 : ℝ), ∃ width : ℝ, 0 < width ∧ width ≤ tolerance ∧ ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 1 radius offset → let image := Cartan.Round.graph base normal offset; Cartan.invariant image → ∀ logq ∈ Cartan.FoldedOuterMeridian.logZone dim cut, ∀ label ∈ Cartan.SharpContinuation.labels, ∃! amount : ℝ, |amount| ≤ 1 / 2 ^ 18 ∧ |amount - height logq label| ≤ width ∧ (Cartan.FoldedOuterMeridian.rayOrbit dim sectionMap logq label amount ∩ image).Nonempty

end Cartan.Spec
