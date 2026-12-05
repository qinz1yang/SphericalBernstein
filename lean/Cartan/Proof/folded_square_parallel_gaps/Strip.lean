import Cartan.Lib.FoldedOrbitGapContinuity
import Cartan.Lib.FoldedOrbitGapReflection
import Cartan.Lib.FoldedOrbitHeightControl
import Cartan.Proof.folded_square_parallel_gaps.Center

noncomputable section

open Set

namespace Cartan.FoldedOrbitGapStrip

open FoldedSquareTube FoldedOrbitGapCenter FoldedOrbitGapForms FoldedOrbitHeightControl

theorem signed_strip {points : Field (Vec 3)} {param logq : ℝ}
    (signed : FoldedMeridian.SignedSection (points logq)) (wall : sliceGap (points logq top) 2 = 0)
    (regular : ∀ label height : ℝ, label ∈ Ioo 0 top → |height| ≤ 1 / 2 ^ 15 →
      sheetBounds points param logq label height ∧ 1 / 4096 ≤ (measureSlice points param logq label).jac ∧
      (measureSlice points param logq label).length ≤ 8)
    {label height : ℝ} (labelMem : label ∈ labels) (heightMem : height ∈ heights) (index : Fin 3) :
    margin / 2 * sourceGap label index ≤ sliceGap (parallelSlice points logq label height) index := by
  have topPos : 0 < top := by dsimp [top]; positivity
  have subset : Icc 0 top ⊆ labels := Icc_subset_Icc (neg_nonpos.mpr topPos.le) le_rfl
  have zeroOk : |(0 : ℝ)| ≤ 1 / 2 ^ 15 := by norm_num
  have half (arg : ℝ) (inside : arg ∈ Icc 0 top) (amp : ℝ) (small : amp ∈ heights) (axis : Fin 3) :
      margin / 2 * sourceGap arg axis ≤ sliceGap (parallelSlice points logq arg amp) axis := by
    have close : closure (Ioo 0 top) = Icc 0 top := closure_Ioo topPos.ne
    have closureMem := close.symm ▸ inside
    have pointCont : ContinuousOn (fun angle => sliceGap (points logq angle) axis) (closure (Ioo 0 top)) := by
      rw [close]
      exact fun angle mem => ((gap_continuous axis).continuousAt.comp
        (signed.contDiffAt angle (subset mem)).continuousAt).continuousWithinAt
    have center : margin * sourceGap arg axis ≤ sliceGap (points logq arg) axis :=
      le_on_closure (fun angle mem => regular_lower signed wall (fun pos hpos => regular pos 0 hpos zeroOk) mem axis)
        (continuous_const.mul (source_continuous axis)).continuousOn pointCont closureMem
    have nonneg : 0 ≤ sliceGap (points logq arg) axis := le_on_closure
      (fun angle mem => ((regular angle 0 mem zeroOk).1.2.2.1 axis).le) continuousOn_const pointCont closureMem
    have normal : |sliceGap (sliceNormal points logq arg) axis| ≤ 65536 * sliceGap (points logq arg) axis :=
      FoldedOrbitGapContinuity.extend_normal_bound axis closureMem (signed.contDiffAt arg (subset inside))
        (mul_nonneg (by norm_num) nonneg) (fun angle mem => normal_gap_bound axis
          (fun outer bound => (regular angle outer mem bound).1))
    rw [parallelSlice, gap_add, gap_smul, gap_smul]
    calc
      _ = 1 / 2 * (margin * sourceGap arg axis) := by ring
      _ ≤ 1 / 2 * sliceGap (points logq arg) axis := mul_le_mul_of_nonneg_left center (by norm_num)
      _ ≤ _ := smaller_height small nonneg normal
  rcases le_total 0 label with pos | neg
  · exact half label ⟨pos, labelMem.2⟩ height heightMem index
  · have inside : -label ∈ Icc 0 top := ⟨neg_nonneg.mpr neg, neg_le_of_neg_le labelMem.1⟩
    have small : -height ∈ heights := ⟨neg_le_neg heightMem.2, neg_le_of_neg_le heightMem.1⟩
    have mirrored := FoldedOrbitGapReflection.parallel_neg signed (subset inside) height
    have source := FoldedOrbitGapReflection.source_neg (-label) index
    rw [neg_neg] at mirrored source
    rw [mirrored, FoldedOrbitGapReflection.mirror_gap, source]
    exact half (-label) inside (-height) small _

end Cartan.FoldedOrbitGapStrip
