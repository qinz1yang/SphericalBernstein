import Cartan.Lib.FoldedHessianStretchJets

noncomputable section

namespace Cartan.FoldedHessianCovectorJets

open FoldedHessianStretchJets FoldedChamberHessianFiber FoldedContactBlockBudget

def inverse (curv angle : ℝ) := ((factor curv angle).val)⁻¹
def rate (curv angle : ℝ) := (factor curv angle).vel / (factor curv angle).val

def inverseJet (curv angle : ℝ) : ScalarJet :=
  let inv := inverse curv angle
  let logRate := rate curv angle
  ⟨inv,-logRate*inv,(1+2*logRate^2)*inv,(-5*logRate-6*logRate^3)*inv⟩

def shearJet (curv angle : ℝ) : ScalarJet :=
  let inv := inverse curv angle
  let logRate := rate curv angle
  ⟨Real.sin angle * inv,inv^2,-2*logRate*inv^2,(2+6*logRate^2)*inv^2⟩

theorem scalar_regular {curv angle : ℝ} (nz : (factor curv angle).val ≠ 0) :
    RegularAt (inverseJet curv) angle ∧ RegularAt (shearJet curv) angle := by
  have base := factor_regular curv angle
  have slope : HasDerivAt (rate curv) (-1 - rate curv angle ^ 2) angle := by
    convert base.vel.div base.val nz using 1 <;> try rfl
    change -1 - rate curv angle ^ 2 = (_ * _ - _ * _) / _
    unfold rate; change _ = (-(factor curv angle).val * _ - _ * _) / _
    field_simp [nz]
  have inv : HasDerivAt (inverse curv) (-rate curv angle * inverse curv angle) angle := by
    convert base.val.inv nz using 1 <;> try rfl
    unfold inverse rate; field_simp [nz]
  constructor
  · refine ⟨inv,?_,?_⟩
    · convert slope.neg.mul inv using 1 <;> first | rfl | dsimp [inverseJet]; ring
    · convert (((slope.pow 2).const_mul 2).const_add 1).mul inv using 1 <;> first | rfl | dsimp [inverseJet]; ring
  · refine ⟨?_,?_,?_⟩
    · convert (Real.hasDerivAt_sin angle).mul inv using 1 <;> try rfl
      dsimp only [shearJet,rate,inverse]; field_simp [nz]; dsimp [factor]
      linear_combination -Real.sin_sq_add_cos_sq angle
    · convert inv.pow 2 using 1 <;> first | rfl | dsimp [shearJet]; ring
    · convert (slope.const_mul (-2)).mul (inv.pow 2) using 1 <;> first | rfl | dsimp [shearJet]; ring

abbrev Linear := Vec 2 →L[ℝ] Vec 2

def entry (row col : Fin 2) : Linear := (EuclideanSpace.proj (𝕜 := ℝ) col).smulRight (PiLp.single 2 row (1:ℝ))

theorem entry_apply (row col : Fin 2) (vec : Vec 2) : entry row col vec = vec col • PiLp.single 2 row (1:ℝ) := rfl

theorem entry_bound (row col : Fin 2) (vec : Vec 2) : ‖entry row col vec‖ ≤ ‖vec‖ := by
  rw [entry_apply,norm_smul,PiLp.norm_single,norm_one,mul_one]; exact PiLp.norm_apply_le vec col

theorem diagonal_bound (left right lim : ℝ) (hl : |left| ≤ lim) (hr : |right| ≤ lim) (vec : Vec 2) :
    ‖(left • entry 0 0 + right • entry 1 1) vec‖ ≤ lim * ‖vec‖ := by
  have lp := (abs_nonneg _).trans hl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg lp (norm_nonneg _))).mp
  have term (val : ℝ) (bound : |val| ≤ lim) (coord : ℝ) : (val*coord)^2 ≤ lim^2*coord^2 := by
    rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact sq_le_sq' (abs_le.mp bound).1 (abs_le.mp bound).2
  simp only [mul_pow,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,add_apply,
    smul_apply,entry_apply,PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  norm_num
  linarith only [term left hl (vec 0),term right hr (vec 1)]

def ratio (fiber : Fiber) := Real.sqrt (1 + fiber.speed^2)
def offset (fiber : Fiber) : Vec 2 := PiLp.single 2 1 fiber.speed

structure LinearJet where
  val : Linear
  vel : Linear
  acc : Linear
  jerk : Linear

def transport (fiber : Fiber) (angle : ℝ) : LinearJet :=
  let inv := inverseJet (fiber.curv 0) angle
  let shear := shearJet (fiber.curv 0) angle
  let lower := fiber.gradient • entry 1 0
  ⟨inv.val • entry 0 0 + ratio fiber • entry 1 1 + shear.val • lower,
    inv.vel • entry 0 0 + shear.vel • lower, inv.acc • entry 0 0 + shear.acc • lower,
    inv.jerk • entry 0 0 + shear.jerk • lower⟩

structure LinearRegularAt (field : ℝ → LinearJet) (angle : ℝ) : Prop where
  val : HasDerivAt (fun arg => (field arg).val) (field angle).vel angle
  vel : HasDerivAt (fun arg => (field arg).vel) (field angle).acc angle
  acc : HasDerivAt (fun arg => (field arg).acc) (field angle).jerk angle

theorem transport_regular {fiber : Fiber} {angle : ℝ} (nz : (factor (fiber.curv 0) angle).val ≠ 0) :
    LinearRegularAt (transport fiber) angle := by
  obtain ⟨inv,shear⟩ := scalar_regular nz
  exact ⟨((inv.val.smul_const (entry 0 0)).add_const (ratio fiber • entry 1 1)).add (shear.val.smul_const (fiber.gradient • entry 1 0)),
    (inv.vel.smul_const (entry 0 0)).add (shear.vel.smul_const (fiber.gradient • entry 1 0)),
    (inv.acc.smul_const (entry 0 0)).add (shear.acc.smul_const (fiber.gradient • entry 1 0))⟩

theorem ratio_ge (fiber : Fiber) : 1 ≤ ratio fiber := by
  rw [ratio,Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg fiber.speed]

theorem offset_bound {fiber : Fiber} (box : fiber.WithinBudget) : ‖offset fiber‖ ≤ 21/25 := by
  rw [offset,PiLp.norm_single,Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 21/25)).mp
  rw [sq_abs]
  have bd := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1301/1000)).mpr box.2.1
  rw [Real.sq_sqrt (by positivity)] at bd; linarith only [bd]

theorem transport_bounds {fiber : Fiber} (box : fiber.WithinBudget) {angle : ℝ} (ha : |angle| ≤ heightGate) (vec : Vec 2) :
    let lin := transport fiber angle
    ‖lin.val vec‖ ≤ 131/100 * ‖vec‖ ∧ ‖lin.vel vec‖ ≤ 71/10 * ‖vec‖ ∧
    ‖lin.acc vec‖ ≤ 74 * ‖vec‖ ∧ ‖lin.jerk vec‖ ≤ 1200 * ‖vec‖ := by
  let curv := fiber.curv 0
  let inv := inverse curv angle
  let logRate := rate curv angle
  obtain ⟨low,_,vel⟩ := factor_bounds box ha 0
  have cp : 0 < (factor curv angle).val := lt_of_lt_of_le (by norm_num) low
  have ip : 0 < inv := inv_pos.mpr cp
  have hi : |inv| ≤ 10001/10000 := by
    rw [abs_of_pos ip]; change ((factor curv angle).val)⁻¹ ≤ _; rw [← one_div,div_le_iff₀ cp]; dsimp only [curv]; linarith only [low]
  have hj : |logRate| ≤ 501/100 := by
    change |(factor curv angle).vel / (factor curv angle).val| ≤ _
    rw [abs_div,abs_of_pos cp,div_le_iff₀ cp]; dsimp only [curv]; unfold heightGate at vel; linarith only [vel,curvature_bound box 0,low]
  have inverseBound : |inv| ≤ 1301/1000 := hi.trans (by norm_num)
  have speedBound : |ratio fiber| ≤ 1301/1000 := by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (ratio_ge fiber))]; exact box.2.1
  have scalar (mult : ℝ) (row col : Fin 2) : ‖(mult • entry row col) vec‖ ≤ |mult| * ‖vec‖ := by
    rw [smul_apply,norm_smul]; exact mul_le_mul_of_nonneg_left (entry_bound ..) (abs_nonneg mult)
  have band (mult : ℝ) : ‖(mult • (fiber.gradient • entry 1 0)) vec‖ ≤ |mult| * (2001/1000) * ‖vec‖ := by
    rw [smul_smul]; exact (scalar _ _ _).trans (by rw [abs_mul]; gcongr; exact box.2.2)
  have both (first second : ℝ) : ‖(first • entry 0 0 + second • (fiber.gradient • entry 1 0)) vec‖ ≤
      (|first| + |second| * (2001/1000)) * ‖vec‖ := by
    rw [add_apply,add_mul]; exact (norm_add_le ..).trans (add_le_add (scalar ..) (band ..))
  have hs := Real.abs_sin_le_abs.trans ha
  have inv2 := pow_le_pow_left₀ (abs_nonneg inv) hi 2
  have log2 := pow_le_pow_left₀ (abs_nonneg logRate) hj 2
  let absRate := |logRate|
  have linSum : |1+2*logRate^2| ≤ 1+2*absRate^2 := by rw [abs_of_nonneg (by positivity)]; simp [absRate]
  have cube : |-5*logRate-6*logRate^3| ≤ 5*absRate+6*absRate^3 := by
    exact (abs_sub ..).trans_eq (by simp [abs_mul,abs_pow,absRate])
  have bandJ : |2+6*logRate^2| ≤ 2+6*absRate^2 := by rw [abs_of_nonneg (by positivity)]; simp [absRate]
  refine ⟨?_, (both ..).trans ?_, (both ..).trans ?_, (both ..).trans ?_⟩
  · change ‖(inv • entry 0 0 + ratio fiber • entry 1 1 + (Real.sin angle * inv) • (fiber.gradient • entry 1 0)) vec‖ ≤ _
    rw [add_apply]
    apply (norm_add_le ..).trans ((add_le_add (diagonal_bound inv _ _ inverseBound speedBound vec) (band _)).trans ?_)
    change _ + |Real.sin angle * inv| * _ * _ ≤ _
    rw [abs_mul]; have mag := mul_le_mul hs hi (abs_nonneg _) (by norm_num [heightGate])
    unfold heightGate at mag; linarith only [mul_le_mul_of_nonneg_right mag (norm_nonneg vec),norm_nonneg vec]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |-logRate * inv| + |inv^2| * _ ≤ _
    rw [abs_mul,abs_neg,abs_pow]; linarith only [mul_le_mul hj hi (abs_nonneg _) (by norm_num),inv2]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |(1+2*logRate^2)*inv| + |(-2*logRate)*inv^2| * _ ≤ _
    simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    grw [linSum,show absRate ≤ 501/100 from hj,hj,hi]; norm_num
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change |(-5*logRate-6*logRate^3)*inv| + |(2+6*logRate^2)*inv^2| * _ ≤ _
    simp only [abs_mul,abs_pow]
    grw [cube,bandJ,show absRate ≤ 501/100 from hj,hi]; norm_num

end Cartan.FoldedHessianCovectorJets
