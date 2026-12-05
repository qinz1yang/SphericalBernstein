import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- Six-jet preparation changes the weighted physical center trace by arbitrarily little, uniformly up to the edges of the regular half chamber on the radial buffer. -/
def folded_slab_weighted_center_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param (Cartan.Folded.roundSection moving rows) logq label - Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) logq label| ≤ tolerance)

end Cartan.Spec
