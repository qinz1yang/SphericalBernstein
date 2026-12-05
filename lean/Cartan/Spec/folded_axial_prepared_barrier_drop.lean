import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- On sufficiently fine prepared rows the normalized trace increment of the axial trial retains three quarters of the fitted quadratic drop, uniformly down to zero amplitude. -/
def folded_axial_prepared_barrier_drop : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let trace := Cartan.contactTrace (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param; ∀ logq label, Cartan.FoldedAxialBarrierContact.regular logq label → ∀ amp : ℝ, |amp| ≤ 1 / 2 ^ 20 → amp * (trace (Cartan.FoldedAxialBarrierContact.trial amp) logq label - trace 0 logq label) ≤ -(3 / 4) * amp ^ 2)

end Cartan.Spec
