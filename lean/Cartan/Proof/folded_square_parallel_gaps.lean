import Cartan.Spec.folded_square_parallel_gaps
import Cartan.Proof.folded_square_parallel_gaps.Strip

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.Proof

open FoldedSquareTube FoldedOrbitGapCenter FoldedOrbitGapForms

private theorem gap_square_log {square : ℝ} (inside : square ∈ Ioo 0 1) :
    ∃ logq : ℝ, Real.exp (2 * logq) / (1 + Real.exp (2 * logq)) = square := by
  refine ⟨Real.log (square / (1 - square)) / 2, ?_⟩
  rw [show 2 * (Real.log (square / (1 - square)) / 2) = Real.log (square / (1 - square)) by ring,
    Real.exp_log (div_pos inside.1 (sub_pos.mpr inside.2))]
  field_simp [ne_of_gt (sub_pos.mpr inside.2)]
  <;> ring

private theorem gap_parallel_congr {first second : Field (Vec 3)} {square logq : ℝ}
    (agree : first square = second logq) (label height : ℝ) :
    parallelSlice first square label height = parallelSlice second logq label height := by
  simp [parallelSlice, sliceNormal, derivAxis, agree]

theorem folded_square_parallel_gaps : Cartan.Spec.folded_square_parallel_gaps := by
  intro data param buffered chart
  refine ⟨margin / 2, by norm_num [margin], ?_⟩
  have interiorBound (square : ℝ) (inside : square ∈ Ioo 0 1) (pair : ℝ × ℝ) (mem : pair ∈ rectangle) (index : Fin 3) :
      margin / 2 * sourceGap pair.1 index ≤ sliceGap (strip (fittedPoints data param) square pair) index := by
    obtain ⟨logq, eqn⟩ := gap_square_log inside
    have agree := chart.atLog logq
    rw [eqn] at agree
    have squareMem : square ∈ Ico 0 1 := ⟨inside.1.le, inside.2⟩
    have signed := chart.signed square squareMem
    have topMem : top ∈ labels := right_mem_Icc.mpr (by linarith [Real.pi_pos])
    have wall := chart.wall square squareMem top topMem 2 source_wall
    rw [agree] at signed wall
    change _ ≤ sliceGap (parallelSlice (fittedPoints data param) square pair.1 pair.2) index
    rw [gap_parallel_congr agree]
    exact FoldedOrbitGapStrip.signed_strip signed wall (buffered.regular logq) mem.1 mem.2 index
  intro square squareMem pair mem index
  rcases squareMem.1.eq_or_lt with zero | pos
  · subst square
    have close : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, by norm_num⟩
    have := mem_closure_iff_nhdsWithin_neBot.mp close
    have continuous := (gap_continuous index).continuousAt.comp_continuousWithinAt (chart.axial pair mem)
    apply le_of_tendsto_of_tendsto (b := 𝓝[Ioo (0 : ℝ) 1] 0) tendsto_const_nhds
      (continuous.mono (fun value (bounds : value ∈ Ioo (0 : ℝ) 1) => bounds.1.le))
    filter_upwards [self_mem_nhdsWithin] with value bounds
    exact interiorBound value bounds pair mem index
  · exact interiorBound square ⟨pos, squareMem.2⟩ pair mem index

end Cartan.Proof
