import Cartan.Defs
import Cartan.Lib.FoldedAxialTraceWindow

namespace Cartan.Spec

/-- There is a cutoff below log(3/8) such that, on sufficiently fine prepared rows, the prepared and fitted axial trial increments agree at every regular site below the cutoff for every real amplitude. -/
def folded_axial_trial_tail_agreement : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∃ left : ℝ, left < Real.log (3 / 8) ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ logq label, logq < left → Cartan.FoldedAxialBarrierContact.regular logq label → ∀ amp : ℝ, Cartan.FoldedAxialTraceWindow.increment (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param logq label amp = Cartan.FoldedAxialTraceWindow.increment (Cartan.angularSlice moving param) param logq label amp)

end Cartan.Spec
