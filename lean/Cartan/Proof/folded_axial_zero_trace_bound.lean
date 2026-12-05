import Cartan.Spec.folded_axial_zero_trace_bound
import Cartan.Proof.folded_fitted_source_trace_density_margin
import Cartan.Proof.folded_source_trace_density_row_stability
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.folded_contact_euler_normal_speed
import Cartan.Proof.folded_parallel_signed_speed_density
import Cartan.Lib.FoldedPrescribedIncrementBalance

namespace Cartan.Proof

open Set Folded SharpContinuation FoldedCenterPreparation FoldedContactNormalVariation

theorem folded_axial_zero_trace_bound : Cartan.Spec.folded_axial_zero_trace_bound := by
  intro moving dim dimension param compact tube cylinder
  obtain ⟨bound, margin, fittedAt⟩ := folded_fitted_source_trace_density_margin moving dim dimension compact tube cylinder
  have stable := folded_source_trace_density_row_stability moving dim dimension tube (1 / 2 ^ 30 - bound) (sub_pos.mpr margin)
  obtain ⟨bufferCut, bufferPos, bufferAt⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  have buffered : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
    refine ⟨bufferCut,bufferPos,?_⟩
    intro rows force ready
    exact bufferAt rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  obtain ⟨cutoff, positive, atRows⟩ := stable.and buffered
  refine ⟨cutoff,positive,?_⟩
  intro rows force ready trace logq label regular
  obtain ⟨close, buffer⟩ := atRows rows force ready
  let sectionMap := roundSection moving rows
  let beta := sectionBeta sectionMap logq label
  have inside := regular.2
  have closed : label ∈ SharpContinuation.labels := ⟨by linarith [inside.1,Real.pi_pos],inside.2.le⟩
  have source : interior beta label := ⟨(FoldedSquareInverse.sectionBeta_facts buffer logq closed).1,inside⟩
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have smooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have small : |(0 : Field ℝ) logq label| ≤ 1 / 2 ^ 23 := by norm_num
  have euler := folded_contact_euler_normal_speed moving dim dimension tube rows caps buffer 0 smooth logq label inside small
  obtain ⟨sign,unitSign,speed⟩ := folded_parallel_signed_speed_density moving dim dimension tube rows caps buffer logq label inside
  have center := FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer logq label inside
  let actual := FoldedBindingSourceLoad.density dim sectionMap beta label
  let fitted := FoldedBindingSourceLoad.density dim (roundSection moving (fittedRows moving param)) beta label
  change |contactTrace (sectionSlice sectionMap) param 0 logq label| ≤ _
  rw [euler, speed 0 smooth small]
  simp only [Pi.zero_apply]
  rw [mul_assoc, center, abs_mul, unitSign, one_mul]
  calc
    |actual| = |(actual - fitted) + fitted| := by rw [sub_add_cancel]
    _ ≤ |actual - fitted| + |fitted| := abs_add_le ..
    _ ≤ (1 / 2 ^ 30 - bound) + bound := add_le_add (close beta label source) (fittedAt beta label source)
    _ = _ := sub_add_cancel ..

end Cartan.Proof
