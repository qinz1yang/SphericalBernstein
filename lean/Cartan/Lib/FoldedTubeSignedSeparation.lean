import Cartan.Lib.FoldedTubeChamberProjection
import Cartan.Lib.FoldedMeridianControl
import Cartan.Lib.ShortMeridianFrame

noncomputable section

open Set
open Cartan.FoldedTubeChamberProjection
open scoped InnerProductSpace

namespace Cartan.FoldedTubeSignedSeparation

theorem signed_separation {points : Field (Vec 3)} {param logq : ℝ}
    (signed : FoldedMeridian.SignedSection (points logq))
    (sheet : ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6), sheetBounds points param logq label 0) :
    ∀ first ∈ Icc (-(Real.pi / 6)) (Real.pi / 6), ∀ second ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    |second - first| ≤ 16 * ‖points logq second - points logq first‖ := by
  let top := Real.pi / 6
  let curve := points logq
  let field := fun label => projection (curve label)
  let half := Icc (0 : ℝ) top
  let full := Icc (-top) top
  have topPos : 0 < top := by dsimp [top]; positivity
  have close : closure (Ioo (0 : ℝ) top) = half := closure_Ioo topPos.ne
  have continuous : ContinuousOn curve half := fun arg mem =>
    (signed.contDiffAt arg ⟨le_trans (by linarith : -top ≤ 0) mem.1, mem.2⟩).continuousAt.continuousWithinAt
  have coord (index : Fin 3) : ContinuousOn (fun arg => curve arg index) half :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) index).continuous.comp_continuousOn continuous
  have orderHalf (arg : ℝ) (mem : arg ∈ half) : ordered (curve arg) := by
    rw [← close] at mem
    refine ⟨le_on_closure (fun arg h => (ordered_of_sheet (sheet arg h)).1) continuousOn_const
      (close ▸ coord 0) mem, ?_⟩
    apply le_on_closure (fun arg h => (ordered_of_sheet (sheet arg h)).2) _ _ mem
    · rw [close]; exact continuousOn_const.mul ((coord 1).pow 2)
    · rw [close]; exact (coord 0).pow 2
  have fieldCont : ContinuousOn field half :=
    (Real.continuous_arctan.comp_continuousOn ((coord 1).div (coord 0) (fun arg mem =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (orderHalf arg mem).1)))).add (continuousOn_const.mul (coord 2))
  have rises (first : ℝ) (left : first ∈ half) (second : ℝ) (right : second ∈ half) (inc : first ≤ second) :
      (second - first) / 2 ≤ field second - field first := by
    have derivBound (arg : ℝ) (mem : arg ∈ _root_.interior half) : 1/2 < deriv field arg := by
      rw [show _root_.interior half = Ioo 0 top from interior_Icc] at mem
      exact projection_rises (points := points) (logq := logq) (label := arg) (sheet arg mem)
    have cmp := (convex_Icc (0 : ℝ) top).mul_sub_le_image_sub_of_le_deriv fieldCont
      (fun arg mem => (differentiableAt_of_deriv_ne_zero
        (by linarith [derivBound arg mem] : deriv field arg ≠ 0)).differentiableWithinAt)
      (fun arg mem => (derivBound arg mem).le) first left second right inc
    linarith only [cmp]
  have odd (arg : ℝ) : field (-arg) = -field arg := by
    dsimp only [field, curve]
    rw [signed.reflect]
    change Real.arctan (-(curve arg 1) / curve arg 0) + 2 * -(curve arg 2) =
      -(Real.arctan (curve arg 1 / curve arg 0) + 2 * curve arg 2)
    rw [neg_div, Real.arctan_neg]
    ring
  have zero : field 0 = 0 := by have eqn := odd 0; rw [neg_zero] at eqn; linarith
  have signedRise (first second : ℝ) (left : first ∈ full) (right : second ∈ full) (inc : first ≤ second) :
      (second - first) / 2 ≤ field second - field first := by
    rcases le_total 0 first with firstPos | firstNeg
    · exact rises _ ⟨firstPos, left.2⟩ _ ⟨firstPos.trans inc, right.2⟩ inc
    rcases le_total second 0 with secondNeg | secondPos
    · have cmp := rises _ ⟨neg_nonneg.mpr secondNeg, neg_le_of_neg_le right.1⟩ _
        ⟨neg_nonneg.mpr firstNeg, neg_le_of_neg_le left.1⟩ (neg_le_neg inc)
      rw [odd, odd] at cmp
      linarith
    · have origin : (0 : ℝ) ∈ half := ⟨le_rfl, topPos.le⟩
      have cmp := rises _ origin _ ⟨neg_nonneg.mpr firstNeg, neg_le_of_neg_le left.1⟩ (neg_nonneg.mpr firstNeg)
      have cmp' := rises _ origin _ ⟨secondPos, right.2⟩ secondPos
      rw [odd, zero] at cmp
      rw [zero] at cmp'
      linarith
  have orderFull (arg : ℝ) (mem : arg ∈ full) : ordered (curve arg) := by
    rcases le_total 0 arg with pos | neg
    · exact orderHalf _ ⟨pos, mem.2⟩
    · have out := orderHalf (-arg) ⟨neg_nonneg.mpr neg, neg_le_of_neg_le mem.1⟩
      simpa only [ordered, curve, signed.reflect, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_sq] using out
  intro first left second right
  have lip := projection_lipschitz (orderFull _ left) (orderFull _ right)
  change |field second - field first| ≤ 8 * ‖curve second - curve first‖ at lip
  change |second - first| ≤ 16 * ‖curve second - curve first‖
  rcases le_total first second with inc | dec
  · rw [abs_of_nonneg (sub_nonneg.mpr inc)]
    linarith [signedRise _ _ left right inc, le_abs_self (field second - field first)]
  · rw [abs_of_nonpos (sub_nonpos.mpr dec)]
    linarith [signedRise _ _ right left dec, neg_le_abs (field second - field first)]

theorem distant_support {points : Field (Vec 3)} {param logq : ℝ} (signed : FoldedMeridian.SignedSection (points logq))
    (sheet : ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6), sheetBounds points param logq label 0) :
    let labels := Icc (-(Real.pi / 6)) (Real.pi / 6)
    InjOn (points logq) labels ∧ ∀ foot ∈ labels, ∀ other ∈ labels, 1/64 < |other-foot| →
      let chord := points logq other - points logq foot
      2 * |⟪sliceNormal points logq foot, chord⟫_ℝ| ≤ 2560 * ‖chord‖ ^ 2 := by
  have separation := signed_separation signed sheet
  constructor
  · intro first left second right equal
    have cmp := separation first left second right
    rw [equal, sub_self, norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at cmp
    exact cmp.symm
  · intro foot left other right far
    let chord := points logq other - points logq foot
    have sep : |other - foot| ≤ 16 * ‖chord‖ := separation foot left other right
    have lower : 1/1024 ≤ ‖chord‖ := by linarith
    have unit : ‖sliceNormal points logq foot‖ ≤ 1 := ShortMeridianFrame.direction_norm_le _
    have cmp := (abs_real_inner_le_norm (sliceNormal points logq foot) chord).trans
      (mul_le_mul_of_nonneg_right unit (norm_nonneg _))
    change 2 * _ ≤ 2560 * ‖chord‖ ^ 2
    nlinarith only [cmp, mul_le_mul_of_nonneg_right lower (norm_nonneg chord), sq_nonneg ‖chord‖]

end Cartan.FoldedTubeSignedSeparation
