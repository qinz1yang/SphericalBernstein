import Cartan.Lib.FoldedSquareSourceGapBounds
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

namespace Cartan.FoldedHessianWallGap

open Set FoldedSquareTube FoldedSquareSourceGapBounds

theorem parallel_error {ref actual : Field (Vec 3)} {tolerance square : ℝ}
    (ht : 0 ≤ tolerance) (close : StripPerturbation ref actual tolerance)
    (hs : square ∈ Ico (0 : ℝ) 1) {pair : ℝ × ℝ} (hp : pair ∈ rectangle) (index : Fin 3) :
    |sliceGap (strip actual square pair) index - sliceGap (strip ref square pair) index| ≤
      4 * tolerance * sourceGap pair.1 index := by
  let err := fun pos => strip actual square pos - strip ref square pos
  rw [← sliceGap_sub]
  change |sliceGap (err pair) index| ≤ _
  rcases sourceGap_control hp.1 index with large | ⟨wall, hw, vanishes, distance⟩
  · linarith only [abs_sliceGap_le (err pair) index, close.value square hs pair hp,
      mul_le_mul_of_nonneg_left large (show 0 ≤ 4 * tolerance by positivity)]
  · let edge := (wall,pair.2)
    have he : edge ∈ rectangle := ⟨hw,hp.2⟩
    have zero : sliceGap (err edge) index = 0 := by
      dsimp only [err]
      rw [sliceGap_sub, close.wall square hs edge he index vanishes, sub_self]
    have inc : ‖err pair - err edge‖ ≤ tolerance * dist pair.1 wall := by
      rw [← dist_eq_norm]
      simpa only [dist_prod_same_right] using
        close.increments square hs (pair.1,pair.2) hp (wall,pair.2) he
    have bound := abs_sliceGap_le (err pair - err edge) index
    rw [sliceGap_sub, zero, sub_zero] at bound
    linarith only [bound, inc, mul_le_mul_of_nonneg_left distance ht, mul_nonneg ht (dist_nonneg.trans distance)]

theorem point_normal_threshold {ref : Field (Vec 3)} {lower eps : ℝ} (hl : 0 < lower)
    (gaps : GapLower ref lower) (he : 0 < eps) : ∃ tolerance : ℝ, 0 < tolerance ∧
    ∀ {actual : Field (Vec 3)}, StripPerturbation ref actual tolerance →
    ∀ square ∈ Ico (0 : ℝ) 1, ∀ label ∈ labels, ∀ index,
      let base := sliceGap (ref square label) index
      |sliceGap (actual square label) index - base| ≤ eps * base ∧
      |sliceGap (sliceNormal actual square label) index - sliceGap (sliceNormal ref square label) index| ≤ eps * base := by
  let offset : ℝ := 1 / 2 ^ 18
  have ho : 0 < offset := by norm_num [offset]
  have sn : 0 < Real.sin offset := Real.sin_pos_of_pos_of_lt_pi ho (by dsimp [offset]; linarith [Real.pi_gt_three])
  let tolerance := eps * lower * Real.sin offset / 8
  have ht : 0 < tolerance := by dsimp [tolerance]; positivity
  refine ⟨tolerance, ht, ?_⟩
  intro actual close square hs label hm idx
  let src := sourceGap label idx
  let base := sliceGap (ref square label) idx
  let dp := sliceGap (actual square label) idx - base
  let dn := sliceGap (sliceNormal actual square label) idx - sliceGap (sliceNormal ref square label) idx
  have hsrc : 0 ≤ src := by
    rcases sourceGap_control hm idx with pos | ⟨_,_,_,pos⟩
    · linarith only [pos]
    · exact dist_nonneg.trans pos
  have mid : (label,0) ∈ rectangle := ⟨hm,by constructor <;> norm_num⟩
  have side : (label,offset) ∈ rectangle := ⟨hm, by constructor <;> norm_num [offset]⟩
  have baseBound : lower * src ≤ base := by simpa [base, src, strip, parallelSlice] using gaps square hs (label,0) mid idx
  have pointBound : |dp| ≤ 4 * tolerance * src := by
    simpa [dp, base, src, strip, parallelSlice] using parallel_error ht.le close hs mid idx
  have sideBound : |Real.cos offset * dp + Real.sin offset * dn| ≤ 4 * tolerance * src := by
    convert parallel_error ht.le close hs side idx using 2
    simp only [dp, dn, base, strip, parallelSlice, FoldedOrbitGapForms.gap_add, FoldedOrbitGapForms.gap_smul]
    ring
  have cancel : |Real.sin offset * dn| ≤ |Real.cos offset * dp + Real.sin offset * dn| + |dp| := by
    have tr := abs_sub (Real.cos offset * dp + Real.sin offset * dn) (Real.cos offset * dp)
    rw [add_sub_cancel_left, abs_mul (Real.cos offset)] at tr
    linarith only [tr, mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos offset, Real.cos_le_one offset⟩) (abs_nonneg dp)]
  have hmain : 8 * tolerance * src ≤ Real.sin offset * (eps * base) := by
    calc
      _ = Real.sin offset * (eps * (lower * src)) := by dsimp [tolerance]; ring
      _ ≤ _ := by gcongr
  have hpos : 0 ≤ base := (mul_nonneg hl.le hsrc).trans baseBound
  have small := mul_le_mul_of_nonneg_right (Real.sin_le_one offset) (mul_nonneg he.le hpos)
  refine ⟨by linarith only [pointBound, hmain, small, mul_nonneg ht.le hsrc], ?_⟩
  rw [abs_mul, abs_of_pos sn] at cancel
  exact (mul_le_mul_iff_right₀ sn).mp (by linarith only [cancel, sideBound, pointBound, hmain])

end Cartan.FoldedHessianWallGap
