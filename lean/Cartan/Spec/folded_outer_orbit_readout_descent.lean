import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- For a closed symmetric set covered by its buffered hits, a unique buffered readout gives the full local orbit closure and is odd on the closed labels. -/
def folded_outer_orbit_readout_descent : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (image : Set (Cartan.Sphere (dim + 5))) (cut : ℝ), 0 < cut → ∀ angle : Cartan.Field ℝ, IsClosed image → (Cartan.invariant image ∧ Cartan.sigma '' image = image) → Cartan.FoldedOuterMeridian.Covered dim sectionMap image cut → Cartan.FoldedOuterMeridian.Reads dim sectionMap image cut angle → (∀ point : Cartan.Sphere (dim + 5), cut < ‖Cartan.Round.nonaxial dim point.val‖ → (point ∈ Cartan.SharpContinuation.graphRange dim sectionMap angle ↔ point ∈ image)) ∧ (∀ logq label, logq ∈ Cartan.FoldedOuterMeridian.logZone dim cut → label ∈ Cartan.SharpContinuation.labels → angle logq (-label) = -angle logq label)

end Cartan.Spec
