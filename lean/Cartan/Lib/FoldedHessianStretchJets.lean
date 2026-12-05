import Cartan.Lib.FoldedContactBlockBudget
import Cartan.Lib.FoldedChamberHessianFiber

noncomputable section

namespace Cartan.FoldedHessianStretchJets

open FoldedContactBlockBudget FoldedChamberHessianFiber

structure ScalarJet where
  val : ℝ
  vel : ℝ
  acc : ℝ
  jerk : ℝ

structure RegularAt (field : ℝ → ScalarJet) (angle : ℝ) : Prop where
  val : HasDerivAt (fun arg => (field arg).val) (field angle).vel angle
  vel : HasDerivAt (fun arg => (field arg).vel) (field angle).acc angle
  acc : HasDerivAt (fun arg => (field arg).acc) (field angle).jerk angle

def ScalarJet.mul (left right : ScalarJet) : ScalarJet :=
  ⟨left.val * right.val, left.vel * right.val + left.val * right.vel,
    left.acc * right.val + 2 * left.vel * right.vel + left.val * right.acc,
    left.jerk * right.val + 3 * left.acc * right.vel + 3 * left.vel * right.acc + left.val * right.jerk⟩

theorem RegularAt.mul {left right : ℝ → ScalarJet} {angle : ℝ} (hl : RegularAt left angle) (hr : RegularAt right angle) :
    RegularAt (fun arg => (left arg).mul (right arg)) angle := by
  refine ⟨hl.val.mul hr.val,?_,?_⟩
  · convert (hl.vel.mul hr.val).add (hl.val.mul hr.vel) using 1 <;> first | rfl | dsimp [ScalarJet.mul]; ring
  · convert ((hl.acc.mul hr.val).add (((hl.vel.const_mul 2).mul hr.vel))).add (hl.val.mul hr.acc) using 1 <;>
      first | rfl | dsimp [ScalarJet.mul]; ring

def factor (curv angle : ℝ) : ScalarJet :=
  let val := Real.cos angle - curv * Real.sin angle
  let dot := -Real.sin angle - curv * Real.cos angle
  ⟨val,dot,-val,-dot⟩

theorem factor_regular (curv angle : ℝ) : RegularAt (factor curv) angle := by
  have val := (Real.hasDerivAt_cos angle).sub ((Real.hasDerivAt_sin angle).const_mul curv)
  refine ⟨val,?_,val.neg⟩
  convert (Real.hasDerivAt_sin angle).neg.sub ((Real.hasDerivAt_cos angle).const_mul curv) using 1 <;>
    first | rfl | dsimp [factor]; ring

def product (curv : Fin 4 → ℝ) (angle : ℝ) : ScalarJet :=
  ((factor (curv 0) angle).mul (factor (curv 1) angle)).mul ((factor (curv 2) angle).mul (factor (curv 3) angle))

theorem product_regular (curv : Fin 4 → ℝ) (angle : ℝ) : RegularAt (product curv) angle :=
  ((factor_regular _ _).mul (factor_regular _ _)).mul ((factor_regular _ _).mul (factor_regular _ _))

theorem product_val (curv : Fin 4 → ℝ) (angle : ℝ) : (product curv angle).val = ∏ idx, (factor (curv idx) angle).val := by
  simp only [product,ScalarJet.mul,Fin.prod_univ_four]; ring

theorem curvature_bound {fiber : Fiber} (box : fiber.WithinBudget) (idx : Fin 4) : |fiber.curv idx| ≤ 5001/1000 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5001/1000)).mp
  rw [sq_abs]; exact (Finset.single_le_sum (fun (i : Fin 4) (_ : i ∈ Finset.univ) => sq_nonneg (fiber.curv i)) (Finset.mem_univ idx)).trans box.1

theorem factor_bounds {fiber : Fiber} (box : fiber.WithinBudget) {angle : ℝ} (ha : |angle| ≤ heightGate) (idx : Fin 4) :
    999999/1000000 ≤ (factor (fiber.curv idx) angle).val ∧ |(factor (fiber.curv idx) angle).val| ≤ 1000001/1000000 ∧
    |(factor (fiber.curv idx) angle).vel| ≤ |fiber.curv idx| + heightGate := by
  have ⟨lo,hi⟩ := stretch_bounds ha (curvature_bound box idx)
  change minStretch _ ≤ (factor (fiber.curv idx) angle).val at lo
  change (factor (fiber.curv idx) angle).val ≤ _ at hi
  have lower : 999999/1000000 ≤ (factor (fiber.curv idx) angle).val := (by norm_num [minStretch,heightGate] : (999999/1000000:ℝ) ≤ minStretch (5001/1000)).trans lo
  have pos : 0 < (factor (fiber.curv idx) angle).val := lt_of_lt_of_le (by norm_num) lower
  refine ⟨lower, ?_, ?_⟩
  · rw [abs_of_pos pos]; exact hi.trans (by norm_num [heightGate])
  have tr := abs_sub (-Real.sin angle) (fiber.curv idx * Real.cos angle)
  rw [abs_neg,abs_mul] at tr
  change |-Real.sin angle - fiber.curv idx * Real.cos angle| ≤ _
  linarith only [tr,Real.abs_sin_le_abs.trans ha,mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos angle,Real.cos_le_one angle⟩) (abs_nonneg (fiber.curv idx))]

structure Bounds (jet : ScalarJet) (mass slots weight : ℝ) : Prop where
  val : |jet.val| ≤ mass
  vel : |jet.vel| ≤ mass * weight
  acc : |jet.acc| ≤ mass * (slots + weight ^ 2)
  jerk : |jet.jerk| ≤ mass * (3 * slots * weight + weight ^ 3)

theorem Bounds.mul {left right : ScalarJet} {lm ls lw rm rs rweight : ℝ}
    (hl : Bounds left lm ls lw) (hr : Bounds right rm rs rweight) :
    Bounds (left.mul right) (lm*rm) (ls+rs) (lw+rweight) := by
  have term {aa bb cc dd : ℝ} (ha : |aa| ≤ cc) (hb : |bb| ≤ dd) : |aa * bb| ≤ cc*dd := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have times {aa bb : ℝ} (nn : ℕ) (ha : |aa| ≤ bb) : |(nn : ℝ)*aa| ≤ nn*bb := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; gcongr
  refine ⟨term hl.val hr.val,?_,?_,?_⟩ <;> dsimp only [ScalarJet.mul]
  · exact (abs_add_le ..).trans ((add_le_add (term hl.vel hr.val) (term hl.val hr.vel)).trans_eq (by ring))
  · calc _ ≤ _ := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
         _ ≤ _ := add_le_add (add_le_add (term hl.acc hr.val) (term (times 2 hl.vel) hr.vel)) (term hl.val hr.acc)
         _ = _ := by ring
  · calc _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
         _ ≤ _ := add_le_add (add_le_add (add_le_add (term hl.jerk hr.val) (term (times 3 hl.acc) hr.vel)) (term (times 3 hl.vel) hr.acc)) (term hl.val hr.jerk)
         _ = _ := by ring

theorem product_bounds {fiber : Fiber} (box : fiber.WithinBudget) {angle : ℝ} (ha : |angle| ≤ heightGate) :
    let jet := product fiber.curv angle
    |jet.val| ≤ 1001/1000 ∧ |jet.vel| ≤ 102/10 ∧ |jet.acc| ≤ 107 ∧ |jet.jerk| ≤ 1200 := by
  let unit : ℝ := 1000001/1000000
  let weight := fun idx => |fiber.curv idx| + heightGate
  have weightPos (idx : Fin 4) : 0 ≤ weight idx := by dsimp [weight,heightGate]; positivity
  have one (idx : Fin 4) : Bounds (factor (fiber.curv idx) angle) unit 1 (weight idx) := by
    obtain ⟨_,hv,hd⟩ := factor_bounds box ha idx
    refine ⟨hv, hd.trans ?_, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right (by norm_num [unit] : 1 ≤ unit) (weightPos idx)]
    · change |-(factor (fiber.curv idx) angle).val| ≤ _
      rw [abs_neg]; exact hv.trans (by nlinarith only [mul_nonneg (by norm_num [unit] : 0 ≤ unit) (sq_nonneg (weight idx))])
    · change |-(factor (fiber.curv idx) angle).vel| ≤ _
      rw [abs_neg]; apply hd.trans; change weight idx ≤ 1000001/1000000 * _; linarith only [weightPos idx,pow_nonneg (weightPos idx) 3]
  have pair (first second : Fin 4) := (one first).mul (one second)
  have bounds := (pair 0 1).mul (pair 2 3)
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun idx => |fiber.curv idx|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cauchy
  have sumAbs : (∑ idx, |fiber.curv idx|) ≤ 10002/1000 := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 10002/1000)).mp
    norm_num at cauchy; linarith only [cauchy,box.1]
  let total := weight 0 + weight 1 + (weight 2 + weight 3)
  have lim : total ≤ 101/10 := by rw [Fin.sum_univ_four] at sumAbs; dsimp [total,weight,heightGate]; linarith only [sumAbs]
  have pos : 0 ≤ total := add_nonneg (add_nonneg (weightPos _) (weightPos _)) (add_nonneg (weightPos _) (weightPos _))
  have sqLim := pow_le_pow_left₀ pos lim 2
  have cuLim := pow_le_pow_left₀ pos lim 3
  change |(product _ _).val| ≤ _ ∧ _
  refine ⟨bounds.val.trans (by norm_num [unit]),bounds.vel.trans ?_,bounds.acc.trans ?_,bounds.jerk.trans ?_⟩
  · change unit*unit*(unit*unit)*total ≤ _; dsimp only [unit]; linarith only [lim]
  · change unit*unit*(unit*unit)*(_ + total^2) ≤ _; dsimp only [unit]; linarith only [sqLim]
  · change unit*unit*(unit*unit)*(3 * _ * total + total^3) ≤ _; dsimp only [unit]; linarith only [cuLim,lim]

end Cartan.FoldedHessianStretchJets
