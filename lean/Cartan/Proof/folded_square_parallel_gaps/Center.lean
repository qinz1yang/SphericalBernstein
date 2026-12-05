import Cartan.Lib.FoldedOrbitGapForms
import Cartan.Proof.folded_square_parallel_gaps.Product

noncomputable section

open Set

namespace Cartan.FoldedOrbitGapCenter

open FoldedSquareTube FoldedOrbitGapForms

abbrev top : ℝ := Real.pi / 6

abbrev margin : ℝ := 1 / (32768 * 24 ^ 2)

private theorem relative_upper {curve : ℝ → Vec 3} (signed : FoldedMeridian.SignedSection curve)
    (speed : ∀ label ∈ Ioo 0 top, ‖deriv curve label‖ ≤ 8) (wall : sliceGap (curve top) 2 = 0)
    {label : ℝ} (mem : label ∈ Ioo 0 top) (index : Fin 3) :
    sliceGap (curve label) index ≤ 24 * sourceGap label index := by
  have topPos : 0 < top := by dsimp [top]; positivity
  have subset : Icc 0 top ⊆ labels := Icc_subset_Icc (neg_nonpos.mpr topPos.le) le_rfl
  have full := subset (Ioo_subset_Icc_self mem)
  have absBound := gap_abs_le (curve label) index
  rw [signed.norm_eq_one label full] at absBound
  have uniform := (le_abs_self (sliceGap (curve label) index)).trans absBound
  obtain ⟨lowerZero, lowerOne, lowerTwo⟩ := half_source_bounds mem
  have close := closure_Ioo topPos.ne
  have openLip : LipschitzOnWith 8 curve (Ioo 0 top) :=
    (convex_Ioo 0 top).lipschitzOnWith_of_nnnorm_deriv_le
      (fun arg inside => (signed.contDiffAt arg (subset (Ioo_subset_Icc_self inside))).differentiableAt (by norm_num)) speed
  have onClosed : ContinuousOn curve (closure (Ioo 0 top)) := by
    rw [close]
    exact fun arg inside => (signed.contDiffAt arg (subset inside)).continuousAt.continuousWithinAt
  have closedLip : LipschitzOnWith 8 curve (Icc 0 top) := close ▸ openLip.closure onClosed
  have distBound := closedLip.dist_le_mul label (Ioo_subset_Icc_self mem) top (right_mem_Icc.mpr topPos.le)
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr mem.2.le)] at distBound
  have wallBound := gap_abs_le (curve label - curve top) 2
  rw [gap_sub, wall, sub_zero] at wallBound
  fin_cases index
  · change sliceGap (curve label) 0 ≤ 24 * sourceGap label 0
    change sliceGap (curve label) 0 ≤ 3 * 1 at uniform
    linarith only [lowerZero, uniform]
  · change sliceGap (curve label) 1 ≤ 24 * sourceGap label 1
    change sliceGap (curve label) 1 ≤ 3 * 1 at uniform
    linarith only [lowerOne, uniform]
  · change sliceGap (curve label) 2 ≤ 24 * sourceGap label 2
    change ‖curve label - curve top‖ ≤ 8 * -(label - top) at distBound
    change top - label ≤ sourceGap label 2 at lowerTwo
    linarith only [lowerTwo, distBound, wallBound, le_abs_self (sliceGap (curve label) 2)]

theorem regular_lower {points : Field (Vec 3)} {param logq : ℝ}
    (signed : FoldedMeridian.SignedSection (points logq)) (wall : sliceGap (points logq top) 2 = 0)
    (regular : ∀ label ∈ Ioo 0 top, sheetBounds points param logq label 0 ∧
      1 / 4096 ≤ (measureSlice points param logq label).jac ∧ (measureSlice points param logq label).length ≤ 8)
    {label : ℝ} (mem : label ∈ Ioo 0 top) (index : Fin 3) :
    margin * sourceGap label index ≤ sliceGap (points logq label) index := by
  let source := sourceGap label
  let target := sliceGap (points logq label)
  obtain ⟨lowerZero, lowerOne, lowerTwo⟩ := half_source_bounds mem
  have sourcePos (axis : Fin 3) : 0 < source axis := by
    fin_cases axis
    · change 0 < sourceGap label 0; linarith
    · change 0 < sourceGap label 1; linarith
    · exact (sub_pos.mpr mem.2).trans_le lowerTwo
  obtain ⟨sheet, jacobian, lengthBound⟩ := regular label mem
  have targetPos (axis : Fin 3) : 0 < target axis := sheet.2.2.1 axis
  have upper (axis : Fin 3) : target axis / source axis ≤ 24 := by
    apply (div_le_iff₀ (sourcePos axis)).2
    exact relative_upper signed (fun arg inside => (regular arg inside).2.2) wall mem axis
  let length := (measureSlice points param logq label).length
  change 1 / 4096 ≤ length * (∏ axis, target axis) / Real.cos (3 * label) at jacobian
  change length ≤ 8 at lengthBound
  have identity : (∏ axis, source axis) = Real.cos (3 * label) := source_product label
  rw [← identity, mul_div_assoc, ← Finset.prod_div_distrib] at jacobian
  have prodNonneg : 0 ≤ ∏ axis, target axis / source axis := Finset.prod_nonneg (fun axis _ => (div_pos (targetPos axis) (sourcePos axis)).le)
  have productBound : 1 / 32768 ≤ ∏ axis, target axis / source axis := by
    linarith only [jacobian, mul_le_mul_of_nonneg_right lengthBound prodNonneg]
  have ratio := FoldedOrbitGapProduct.from_product (fun axis => target axis / source axis)
    (fun axis => (div_pos (targetPos axis) (sourcePos axis)).le) upper productBound index
  exact (le_div_iff₀ (sourcePos index)).mp ratio

end Cartan.FoldedOrbitGapCenter
