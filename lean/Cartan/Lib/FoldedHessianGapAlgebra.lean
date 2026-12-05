import Cartan.Lib.FoldedHessianMeridianComparison

noncomputable section

namespace Cartan.FoldedHessianGapAlgebra

open FoldedChamberHessianFiber

theorem ratio_error {base moved normal next eps : ℝ}
    (pos : 0 < base) (small : eps ≤ 1 / 2) (hc : |normal / base| ≤ 5)
    (hx : |moved - base| ≤ eps * base) (hn : |next - normal| ≤ eps * base) :
    0 < moved ∧ |-next / moved - -normal / base| ≤ 12 * eps := by
  have ep : 0 ≤ eps := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) pos
  have half : base / 2 ≤ moved := by linarith only [(abs_le.mp hx).1, mul_le_mul_of_nonneg_right small pos.le]
  have hm : 0 < moved := (half_pos pos).trans_le half
  have eq : -next / moved - -normal / base = ((normal / base) * (moved - base) - (next - normal)) / moved := by
    field_simp [pos.ne',hm.ne']; ring
  refine ⟨hm, ?_⟩
  rw [eq,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  have bound := abs_sub ((normal / base) * (moved - base)) (next - normal)
  rw [abs_mul] at bound
  linarith only [bound, hn, mul_le_mul hc hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5),
    mul_le_mul_of_nonneg_left half (show 0 ≤ 12 * eps by positivity)]

private theorem product_step {left right multiple eps : ℝ} (he : eps ≤ 1)
    (hl : |left - 1| ≤ multiple * eps) (hr : |right - 1| ≤ eps) :
    |left * right - 1| ≤ (2 * multiple + 1) * eps := by
  have br : |right| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub right 1, abs_one (α := ℝ)]
  have eq : left * right - 1 = (left - 1) * right + (right - 1) := by ring
  rw [eq]
  have tr := abs_add_le ((left - 1) * right) (right - 1)
  rw [abs_mul] at tr
  linarith only [tr,hr,mul_le_mul hl br (abs_nonneg _) ((abs_nonneg _).trans hl)]

theorem four_factors {first second third fourth eps : ℝ} (he : eps ≤ 1)
    (ha : |first-1| ≤ eps) (hb : |second-1| ≤ eps) (hc : |third-1| ≤ eps) (hd : |fourth-1| ≤ eps) :
    |first * second * third * fourth - 1| ≤ 15 * eps := by
  have a : |first - 1| ≤ 1 * eps := by simpa using ha
  convert product_step he (product_step he (product_step he a hb) hc) hd using 1; ring

theorem mass_error {old new : Slice} {label eps : ℝ}
    (he : eps ≤ 1) (hp : 0 < old.length) (cosPos : 0 < Real.cos (3*label))
    (bg : ∀ index, 0 < sliceGap old.point index)
    (oj : old.jac = old.length * (∏ index, sliceGap old.point index) / Real.cos (3*label))
    (nj : new.jac = new.length * (∏ index, sliceGap new.point index) / Real.cos (3*label))
    (gapClose : ∀ index, |sliceGap new.point index - sliceGap old.point index| ≤ eps * sliceGap old.point index)
    (scaleClose : |new.length * √(1 + new.speed ^ 2) / (old.length * √(1 + old.speed ^ 2)) - 1| ≤ eps) :
    |massRatio new - massRatio old| ≤ 15 * eps * massRatio old := by
  let ratio := fun index => sliceGap new.point index / sliceGap old.point index
  have each (index : Fin 3) : |ratio index - 1| ≤ eps := by
    rw [show ratio index - 1 = (sliceGap new.point index - sliceGap old.point index) / sliceGap old.point index by
      dsimp [ratio]; field_simp [(bg index).ne'], abs_div,abs_of_pos (bg index)]
    exact (div_le_iff₀ (bg index)).mpr (gapClose index)
  let combined := new.length * √(1 + new.speed ^ 2) / (old.length * √(1 + old.speed ^ 2)) * ratio 0 * ratio 1 * ratio 2
  have bound : |combined - 1| ≤ 15 * eps := four_factors he scaleClose (each 0) (each 1) (each 2)
  have orPos : 0 < √(1 + old.speed ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have oldPos : 0 < massRatio old := by unfold massRatio; rw [oj]; exact mul_pos (div_pos (mul_pos hp (Finset.prod_pos fun idx _ => bg idx)) cosPos) orPos
  have eq : massRatio new - massRatio old = (combined - 1) * massRatio old := by
    unfold massRatio; rw [oj,nj]; simp only [combined,ratio,Fin.prod_univ_three]
    field_simp [hp.ne',orPos.ne',cosPos.ne',(bg 0).ne',(bg 1).ne',(bg 2).ne']
  rw [eq,abs_mul,abs_of_pos oldPos]; exact mul_le_mul_of_nonneg_right bound oldPos.le

theorem curvature_entry {fiber : Fiber} (shape : (∑ idx, fiber.curv idx ^ 2) ≤ 25) (idx : Fin 4) : |fiber.curv idx| ≤ 5 := by
  have part := Finset.single_le_sum (fun (i : Fin 4) (_ : i ∈ Finset.univ) => sq_nonneg (fiber.curv i)) (Finset.mem_univ idx)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp
  rw [sq_abs]; linarith only [shape,part]

theorem within_of_close {orig actual : Fiber} (shape : (∑ idx, orig.curv idx ^ 2) ≤ 25)
    (speed : √(1 + orig.speed ^ 2) ≤ 13 / 10) (grad : |orig.gradient| ≤ 2)
    (c : ∀ idx, |actual.curv idx - orig.curv idx| ≤ 1 / 100000)
    (s : |actual.speed - orig.speed| ≤ 1 / 100000) (g : |actual.gradient - orig.gradient| ≤ 1 / 100000) : actual.WithinBudget := by
  have sqErr {aa bb : ℝ} (big : |bb| ≤ 5) (close : |aa-bb| ≤ 1 / 100000) : aa^2 ≤ bb^2 + 1 / 1000 := by
    have offset := sq_le_sq' (abs_le.mp close).1 (abs_le.mp close).2
    have mulBound : |bb * (aa-bb)| ≤ 5 * (1 / 100000 : ℝ) := by
      rw [abs_mul]; exact mul_le_mul big close (abs_nonneg _) (by norm_num)
    have cross := abs_le.mp mulBound
    nlinarith only [offset,cross.2]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun (idx : Fin 4) _ => sqErr (curvature_entry shape idx) (c idx)
  rw [Finset.sum_add_distrib] at sum
  have speedSq := Real.sq_sqrt (by positivity : 0 ≤ 1 + orig.speed ^ 2)
  have speedBound := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 13/10)).mpr speed
  have absSpeed : |orig.speed| ≤ 5 := abs_le.mpr ⟨by nlinarith only [speedSq,speedBound],by nlinarith only [speedSq,speedBound]⟩
  refine ⟨?_, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩, ?_⟩
  · norm_num at sum ⊢; linarith only [sum,shape]
  · linarith only [sqErr absSpeed s,speedBound,speedSq]
  · linarith only [abs_sub_abs_le_abs_sub actual.gradient orig.gradient,g,grad]

end Cartan.FoldedHessianGapAlgebra
