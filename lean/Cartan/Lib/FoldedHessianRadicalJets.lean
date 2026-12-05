import Cartan.Lib.FoldedChamberHessianFiber

noncomputable section

namespace Cartan.FoldedHessianRadicalJets

open scoped InnerProductSpace

def root (point : Vec 2) := Real.sqrt (1 + ⟪point,point⟫_ℝ)
def first (point vec : Vec 2) := ⟪point,vec⟫_ℝ / root point
def second (point left right : Vec 2) := (⟪left,right⟫_ℝ - first point left * first point right) / root point
def third (point step left right : Vec 2) := -(second point step left * first point right +
  second point step right * first point left + second point left right * first point step) / root point

theorem root_ge (point : Vec 2) : 1 ≤ root point := by
  rw [root,real_inner_self_eq_norm_sq,Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖point‖]

theorem root_sq (point : Vec 2) : root point ^ 2 = 1 + ‖point‖ ^ 2 := by
  unfold root; rw [real_inner_self_eq_norm_sq, Real.sq_sqrt (by positivity)]

theorem root_deriv {path : ℝ → Vec 2} {vel : Vec 2} {time : ℝ} (hp : HasDerivAt path vel time) :
    HasDerivAt (fun arg => root (path arg)) (first (path time) vel) time := by
  have inner := hp.inner ℝ hp
  have result := (inner.const_add 1).sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
  convert result using 1 <;> try rfl
  unfold first root; rw [real_inner_comm vel (path time)]; ring

theorem first_deriv {path field : ℝ → Vec 2} {vel change : Vec 2} {time : ℝ}
    (hp : HasDerivAt path vel time) (hf : HasDerivAt field change time) :
    HasDerivAt (fun arg => first (path arg) (field arg))
      (second (path time) vel (field time) + first (path time) change) time := by
  have nz := (lt_of_lt_of_le zero_lt_one (root_ge (path time))).ne'
  have result := (hp.inner ℝ hf).div (root_deriv hp) nz
  convert result using 1 <;> try rfl
  unfold second first; field_simp [nz]; ring

theorem second_deriv {path left right : ℝ → Vec 2} {vel ldot rdot : Vec 2} {time : ℝ}
    (hp : HasDerivAt path vel time) (hl : HasDerivAt left ldot time) (hr : HasDerivAt right rdot time) :
    HasDerivAt (fun arg => second (path arg) (left arg) (right arg))
      (third (path time) vel (left time) (right time) + second (path time) ldot (right time) +
        second (path time) (left time) rdot) time := by
  have nz := (lt_of_lt_of_le zero_lt_one (root_ge (path time))).ne'
  have result := ((hl.inner ℝ hr).sub ((first_deriv hp hl).mul (first_deriv hp hr))).div (root_deriv hp) nz
  convert result using 1 <;> try rfl
  unfold third second; simp only [Pi.sub_apply,Pi.mul_apply]; field_simp [nz]; ring

theorem first_bound (point vec : Vec 2) : |first point vec| ≤ ‖vec‖ := by
  have pos := lt_of_lt_of_le zero_lt_one (root_ge point)
  have hn : ‖point‖ ≤ root point := (sq_le_sq₀ (norm_nonneg _) pos.le).mp (by rw [root_sq]; linarith)
  rw [first,abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm ‖vec‖]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem first_small {point : Vec 2} (small : ‖point‖ ≤ 17/20) (vec : Vec 2) :
    |first point vec| ≤ 2/3 * ‖vec‖ := by
  have pos := lt_of_lt_of_le zero_lt_one (root_ge point)
  have hn : ‖point‖ ≤ 2/3 * root point := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [sq_le_sq₀ (norm_nonneg point) (by norm_num : (0:ℝ) ≤ 17/20) |>.mpr small,root_sq point]
  rw [first,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  calc _ ≤ ‖point‖ * ‖vec‖ := abs_real_inner_le_norm ..
       _ ≤ (2/3 * root point) * ‖vec‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
       _ = _ := by ring

theorem second_bound (point left right : Vec 2) : |second point left right| ≤ 2 * ‖left‖ * ‖right‖ := by
  have hg := root_ge point
  rw [second, abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one hg),div_le_iff₀ (lt_of_lt_of_le zero_lt_one hg)]
  have tr := abs_sub ⟪left,right⟫_ℝ (first point left * first point right)
  rw [abs_mul] at tr
  linarith only [tr,abs_real_inner_le_norm left right,mul_le_mul (first_bound point left) (first_bound point right)
    (abs_nonneg _) (norm_nonneg _),mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * ‖left‖ * ‖right‖ by positivity)]

theorem third_bound (point step left right : Vec 2) :
    |third point step left right| ≤ 6 * ‖step‖ * ‖left‖ * ‖right‖ := by
  have hg := root_ge point
  have term (one two three : Vec 2) : |second point one two * first point three| ≤ 2 * ‖one‖ * ‖two‖ * ‖three‖ := by
    rw [abs_mul]; exact mul_le_mul (second_bound ..) (first_bound ..) (abs_nonneg _) (by positivity)
  rw [third,abs_div,abs_neg,abs_of_pos (lt_of_lt_of_le zero_lt_one hg),div_le_iff₀ (lt_of_lt_of_le zero_lt_one hg)]
  calc _ ≤ |second point step left * first point right| + |second point step right * first point left| +
          |second point left right * first point step| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
       _ ≤ _ := by linarith only [term step left right,term step right left,term left right step,
         mul_le_mul_of_nonneg_left hg (show 0 ≤ 6 * ‖step‖ * ‖left‖ * ‖right‖ by positivity)]

end Cartan.FoldedHessianRadicalJets
