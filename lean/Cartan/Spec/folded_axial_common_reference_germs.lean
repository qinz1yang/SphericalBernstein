import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- One smooth buffered comparison section has the same two-variable slice germ as every sufficiently fine center at every regular label on a common closed left half-line. -/
def folded_axial_common_reference_germs : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∃ refRows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) refRows ∧ Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving refRows) ∧ ∃ left : ℝ, left ≤ 0 ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ time ∈ Set.Iic left, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), Filter.EventuallyEq (nhds (time, label)) (Function.uncurry (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows))) (Function.uncurry (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving refRows))))

end Cartan.Spec
