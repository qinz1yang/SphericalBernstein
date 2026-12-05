import Cartan.Spec.folded_sharp_prepared_cayley_cap_metric_germs
import Cartan.Proof.folded_square_radial_stability
import Cartan.Lib.FoldedPreparedMassControl
import Cartan.Lib.FoldedCayleyMetricLocality

namespace Cartan.Proof

open Folded FoldedCenterPreparation

theorem folded_sharp_prepared_cayley_cap_metric_germs :
    Cartan.Spec.folded_sharp_prepared_cayley_cap_metric_germs := by
  intro moving dim _
  dsimp only
  intro tube
  let param := SharpContinuation.parameter dim
  obtain ⟨window, compact, agree⟩ := FoldedPreparedMassControl.cap_germs tube
  obtain ⟨_, cutoff, positive, descent⟩ := folded_square_radial_stability moving param tube
  refine ⟨window, compact, cutoff, positive, ?_⟩
  intro rows force ready logq label amplitude outside inside _
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have same := agree rows caps (descent rows caps close) (logq, label) outside inside
  exact FoldedCayleyMetricLocality.metric_germ param (coord := ![logq, label, amplitude, 0, 0, 0]) same

end Cartan.Proof
