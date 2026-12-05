import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- The base height has a jointly continuous extension in the nonnegative axial parameter exp(logq), including the closed labels at axial parameter zero. -/
def folded_outer_height_extends_to_axial_face : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → ∃ extended : Cartan.Field ℝ, ContinuousOn (Function.uncurry extended) (Set.Ici (0 : ℝ) ×ˢ Cartan.SharpContinuation.labels) ∧ ∀ logq : ℝ, ∀ label ∈ Cartan.SharpContinuation.labels, extended (Real.exp logq) label = height logq label

end Cartan.Spec
