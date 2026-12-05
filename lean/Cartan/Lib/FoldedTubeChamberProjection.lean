import Cartan.Defs

noncomputable section

open Set
open scoped Topology InnerProductSpace

namespace Cartan.FoldedTubeChamberProjection

def projection (point : Vec 3) : ℝ := Real.arctan (point 1 / point 0) + 2 * point 2

private theorem arctan_contraction (first second : ℝ) :
    |Real.arctan second - Real.arctan first| ≤ |second - first| := by
  have derivBound (arg : ℝ) : ‖deriv Real.arctan arg‖ ≤ 1 := by
    rw [(Real.hasDerivAt_arctan arg).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg arg])
  simpa only [Real.norm_eq_abs, one_mul] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun arg _ => (Real.hasDerivAt_arctan arg).differentiableAt) (fun arg _ => derivBound arg)
    (mem_univ first) (mem_univ second)

def ordered (point : Vec 3) : Prop := 1 / 5 ≤ point 0 ∧ 3 * point 1 ^ 2 ≤ point 0 ^ 2

theorem ordered_of_sheet {points : Field (Vec 3)} {param logq label height : ℝ}
    (sheet : sheetBounds points param logq label height) : ordered (points logq label) := by
  let point := points logq label
  have pos : 0 < point 0 := sheet.2.2.1 0
  have left : 0 < point 0 + √3 * point 1 := sheet.2.2.1 1
  have right : 0 < point 0 - √3 * point 1 := sheet.2.2.1 2
  have radius : 1 / 16 < point 0 ^ 2 + point 1 ^ 2 := sheet.2.2.2.1
  have cone : 3 * point 1 ^ 2 ≤ point 0 ^ 2 := by
    nlinarith only [mul_nonneg left.le right.le, congrArg (fun arg : ℝ => arg * point 1 ^ 2)
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]
  exact ⟨le_of_sq_le_sq (a := 1/5) (b := point 0) (by linarith) pos.le, cone⟩

theorem projection_lipschitz {first second : Vec 3} (left : ordered first) (right : ordered second) :
    |projection second - projection first| ≤ 8 * ‖second - first‖ := by
  let chord := second - first
  have firstPos : 0 < first 0 := lt_of_lt_of_le (by norm_num) left.1
  have secondPos : 0 < second 0 := lt_of_lt_of_le (by norm_num) right.1
  let ratio := first 1 / first 0
  have ratioBound : 3 * ratio ^ 2 ≤ 1 := by
    dsimp only [ratio]
    rw [div_pow, ← mul_div_assoc, div_le_one (sq_pos_of_pos firstPos)]
    exact left.2
  have ratioEq : second 1 / second 0 - first 1 / first 0 = (chord 1 - ratio * chord 0) / second 0 := by
    change _ = (second 1 - first 1 - first 1 / first 0 * (second 0 - first 0)) / second 0
    field_simp
    ring
  have normEq : ‖chord‖ ^ 2 = chord 0 ^ 2 + chord 1 ^ 2 + chord 2 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]
  have num : |chord 1 - ratio * chord 0| ≤ 6/5 * ‖chord‖ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, normEq]
    nlinarith only [sq_nonneg (chord 0 + ratio * chord 1),
      mul_nonneg (sub_nonneg.mpr ratioBound) (add_nonneg (sq_nonneg (chord 0)) (sq_nonneg (chord 1))),
      sq_nonneg (chord 0), sq_nonneg (chord 1), sq_nonneg (chord 2)]
  have angle := arctan_contraction (first 1 / first 0) (second 1 / second 0)
  rw [ratioEq, abs_div, abs_of_pos secondPos] at angle
  have ratioLip : |chord 1 - ratio * chord 0| / second 0 ≤ 6 * ‖chord‖ := by
    apply (div_le_iff₀ secondPos).mpr
    nlinarith only [num, mul_le_mul_of_nonneg_left right.1 (norm_nonneg chord)]
  have last : |chord 2| ≤ ‖chord‖ := PiLp.norm_apply_le chord 2
  unfold projection
  rw [show Real.arctan (second 1 / second 0) + 2 * second 2 - (Real.arctan (first 1 / first 0) +
      2 * first 2) = Real.arctan (second 1 / second 0) - Real.arctan (first 1 / first 0) + 2 * chord 2 by
        change _ = _ + 2 * (second 2 - first 2); ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change _ ≤ 8 * ‖chord‖
  linarith

theorem projection_rises {points : Field (Vec 3)} {param logq label height : ℝ}
    (sheet : sheetBounds points param logq label height) :
    1 / 2 < deriv (fun arg => projection (points logq arg)) label := by
  let curve := points logq
  let tangent := deriv curve label
  have speed : 0 < ‖tangent‖ := sheet.1
  have regular := (differentiableAt_of_deriv_ne_zero (norm_pos_iff.mp speed)).hasDerivAt
  have comp (index : Fin 3) : HasDerivAt (fun arg => curve arg index) (tangent index) label :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) index).hasFDerivAt.comp_hasDerivAt label regular
  have pos : 0 < curve label 0 := sheet.2.2.1 0
  have radial : 1 / 16 < curve label 0 ^ 2 + curve label 1 ^ 2 := sheet.2.2.2.1
  have formula := (((comp 1).div (comp 0) pos.ne').arctan).add ((comp 2).const_mul 2)
  change 1 / 2 < deriv (fun arg => Real.arctan (curve arg 1 / curve arg 0) + 2 * curve arg 2) label
  rw [show deriv (fun arg => Real.arctan (curve arg 1 / curve arg 0) + 2 * curve arg 2) label = _ from formula.deriv]
  have bound : 1 / 2 < (curve label 0 * tangent 1 - curve label 1 * tangent 0) /
      (curve label 0 ^ 2 + curve label 1 ^ 2) + 2 * tangent 2 := sheet.2.2.2.2.1
  convert bound using 1
  simp only [Pi.div_apply]
  field_simp

theorem positive_separation {points : Field (Vec 3)} {param logq top : ℝ}
    (sheet : ∀ label ∈ Ioo (0 : ℝ) top, sheetBounds points param logq label 0)
    {first second : ℝ} (left : first ∈ Ioo (0 : ℝ) top) (right : second ∈ Ioo (0 : ℝ) top)
    (increasing : first ≤ second) :
    (second - first) / 2 ≤ projection (points logq second) - projection (points logq first) := by
  let field := fun label => projection (points logq label)
  have diff (arg : ℝ) (mem : arg ∈ Ioo (0 : ℝ) top) : DifferentiableAt ℝ field arg := by
    have bound : 1/2 < deriv field arg := projection_rises (sheet arg mem)
    exact differentiableAt_of_deriv_ne_zero (by linarith)
  have cmp := (convex_Ioo (0 : ℝ) top).mul_sub_le_image_sub_of_le_deriv
    (fun arg mem => (diff arg mem).continuousAt.continuousWithinAt)
    (fun arg mem => (diff arg (interior_subset mem)).differentiableWithinAt)
    (fun arg mem => (projection_rises (sheet arg (interior_subset mem))).le)
    first left second right increasing
  linarith only [cmp]

end Cartan.FoldedTubeChamberProjection
