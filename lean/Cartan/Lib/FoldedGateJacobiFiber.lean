import Cartan.Lib.FoldedGateJacobiJets
import Cartan.Lib.FoldedHessianScaledFiber

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateJacobiFiber

open FoldedChamberHessianFiber FoldedContactJetIntegration FoldedGateJacobiJets

abbrev Data := (Fin 4 → ℝ) × ℝ × ℝ

def pack (height : ℝ) (cov : Vec 2) : Vec 3 := !₂[height, cov 0, cov 1]

def tail (vec : Vec 3) : Vec 2 := !₂[vec 1, vec 2]

theorem pack_tail (vec : Vec 3) : pack (vec 0) (tail vec) = vec := by ext index; fin_cases index <;> rfl

theorem tail_pack (height : ℝ) (cov : Vec 2) : tail (pack height cov) = cov := by ext index; fin_cases index <;> rfl

theorem norm_sq_parts (vec : Vec 3) : vec 0 ^ 2 + ‖tail vec‖ ^ 2 = ‖vec‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, tail, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]

def params (fiber : Fiber) : Data := (fiber.curv, fiber.speed, fiber.gradient)

def lagrangian (data : Data) (vec : Vec 3) := (Fiber.mk data.1 data.2.1 data.2.2).density (vec 0) (tail vec)

def gradient (data : Data) := fderiv ℝ (lagrangian data)

def hessian (data : Data) := fderiv ℝ (gradient data)

def regularAt (data : Data) (vec : Vec 3) := Real.cos (vec 0) - data.1 0 * Real.sin (vec 0) ≠ 0

theorem lagrangian_smooth {data : Data} {vec : Vec 3} (good : regularAt data vec) :
    ContDiffAt ℝ ∞ (Function.uncurry lagrangian) (data, vec) := by
  let stretch (arg : Data × Vec 3) (index : Fin 4) := Real.cos (arg.2 0) - arg.1.1 index * Real.sin (arg.2 0)
  let ratio (arg : Data × Vec 3) := Real.sqrt (1 + arg.1.2.1 ^ 2)
  let meridian (arg : Data × Vec 3) := arg.2 1 / stretch arg 0
  have stretchSmooth (index : Fin 4) : ContDiff ℝ ∞ (fun arg => stretch arg index) := by dsimp only [stretch]; fun_prop
  have ratioSmooth : ContDiff ℝ ∞ ratio := by
    apply ContDiff.sqrt
    · fun_prop
    · intro arg; positivity
  have along : ContDiffAt ℝ ∞ meridian (data, vec) := by
    exact ContDiffAt.div (f := fun arg : Data × Vec 3 => arg.2 1) (x := (data, vec))
      (by fun_prop) (stretchSmooth 0).contDiffAt good
  have normal : ContDiffAt ℝ ∞ (fun arg : Data × Vec 3 => arg.1.2.1 + ratio arg * arg.2 2 +
      Real.sin (arg.2 0) * arg.1.2.2 * meridian arg) (data, vec) := by fun_prop
  change ContDiffAt ℝ ∞ (fun arg : Data × Vec 3 => (∏ index, stretch arg index) * Real.sqrt
    (1 + meridian arg ^ 2 + (arg.1.2.1 + ratio arg * arg.2 2 + Real.sin (arg.2 0) * arg.1.2.2 * meridian arg) ^ 2) /
    ratio arg) (data, vec)
  apply ContDiffAt.div _ ratioSmooth.contDiffAt (Real.sqrt_pos.mpr (by positivity)).ne'
  apply ContDiffAt.mul
  · fun_prop
  · exact ((contDiffAt_const.add (along.pow 2)).add (normal.pow 2)).sqrt (by positivity)

private theorem partial_smooth {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]
    {field : Data → Vec 3 → target} {data : Data} {vec : Vec 3}
    (good : ContDiffAt ℝ ∞ (Function.uncurry field) (data, vec)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun coeff => fderiv ℝ (field coeff))) (data, vec) := by
  let family (arg : Data × Vec 3) (j : Vec 3) := field arg.1 j
  have projection : ContDiff ℝ ∞ (fun arg : (Data × Vec 3) × Vec 3 => (arg.1.1, arg.2)) := by fun_prop
  have smooth : ContDiffAt ℝ ∞ (Function.uncurry family) ((data, vec), vec) :=
    good.comp (f := fun arg : (Data × Vec 3) × Vec 3 => (arg.1.1, arg.2)) ((data, vec), vec) projection.contDiffAt
  exact smooth.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

theorem gradient_smooth {data : Data} {vec : Vec 3} (good : regularAt data vec) :
    ContDiffAt ℝ ∞ (Function.uncurry gradient) (data, vec) := partial_smooth (lagrangian_smooth good)

theorem hessian_smooth {data : Data} {vec : Vec 3} (good : regularAt data vec) :
    ContDiffAt ℝ ∞ (Function.uncurry hessian) (data, vec) := partial_smooth (gradient_smooth good)

theorem hessian_symm {data : Data} {vec : Vec 3} (good : regularAt data vec) (left right : Vec 3) :
    hessian data vec left right = hessian data vec right left :=
  ((lagrangian_smooth good).comp (f := fun arg : Vec 3 => (data, arg)) _ (by fun_prop)).isSymmSndFDerivAt (by simp) |>.eq left right

theorem line_first {data : Data} {base ray : Vec 3} {amp : ℝ} (good : regularAt data (base + amp • ray)) :
    HasDerivAt (fun time : ℝ => lagrangian data (base + time • ray)) (gradient data (base + amp • ray) ray) amp := by
  have smooth := (lagrangian_smooth good).comp (f := fun arg : Vec 3 => (data, arg)) _ (by fun_prop)
  exact (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt amp
    (by simpa using (hasDerivAt_const amp base).add ((hasDerivAt_id' amp).smul_const ray))

theorem line_second {data : Data} {base ray : Vec 3} (test : Vec 3) {amp : ℝ} (good : regularAt data (base + amp • ray)) :
    HasDerivAt (fun time : ℝ => gradient data (base + time • ray) test) (hessian data (base + amp • ray) ray test) amp := by
  have smooth : ContDiffAt ℝ ∞ (gradient data) (base + amp • ray) :=
    (gradient_smooth good).comp (f := fun arg : Vec 3 => (data, arg)) (base + amp • ray) (by fun_prop)
  have path : HasDerivAt (fun time : ℝ => base + time • ray) ray amp := by
    simpa using ((hasDerivAt_id' amp).smul_const ray).const_add base
  have along : HasDerivAt (fun time : ℝ => gradient data (base + time • ray)) (hessian data (base + amp • ray) ray) amp :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt amp path
  simpa using along.clm_apply (hasDerivAt_const amp test)

theorem diagonal {fiber : Fiber} {base : Vec 3} (good : regularAt (params fiber) base) (ray : Vec 3) :
    hessian (params fiber) base ray ray = fiber.hessian (base 0) (tail base) (ray 0) (tail ray) := by
  let along (amp : ℝ) := base + amp • ray
  have cont : Continuous (fun amp => Real.cos (along amp 0) - fiber.curv 0 * Real.sin (along amp 0)) := by dsimp [along]; fun_prop
  have near : ∀ᶠ amp in 𝓝 (0 : ℝ), regularAt (params fiber) (along amp) :=
    cont.continuousAt.eventually_ne (by simpa [along, regularAt, params] using good)
  have density : (fun amp : ℝ => fiber.density (base 0 + amp * ray 0) (tail base + amp • tail ray)) =
      fun amp => lagrangian (params fiber) (along amp) := by
    funext amp
    have eqn : tail (along amp) = tail base + amp • tail ray := by ext index; fin_cases index <;> rfl
    simp only [lagrangian, params, eqn]; rfl
  have first : deriv (fun amp => lagrangian (params fiber) (along amp)) =ᶠ[𝓝 0] fun amp => gradient (params fiber) (along amp) ray :=
    near.mono fun _ inside => (line_first inside).deriv
  rw [Fiber.hessian, density, first.deriv_eq]
  simpa [along] using (line_second (base := base) (ray := ray) ray (amp := 0) (by simpa using good)).deriv.symm

theorem mixed_of_diagonal {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space]
    (form : Space →L[ℝ] Space →L[ℝ] ℝ) (symm : ∀ left right, form left right = form right left) {loss : ℝ}
    (diag : ∀ vec, |form vec vec| ≤ loss * ‖vec‖ ^ 2) (left right : Space) :
    |form left right| ≤ loss * ‖left‖ * ‖right‖ := by
  have unit (first second : Space) (hone : ‖first‖ = 1) (htwo : ‖second‖ = 1) : |form first second| ≤ loss := by
    have scale := congrArg (loss * ·) (parallelogram_law_with_norm ℝ first second)
    rw [hone, htwo] at scale
    have lo := (abs_le.mp (diag (first + second))).1
    have hi := (abs_le.mp (diag (first - second))).2
    have lo' := (abs_le.mp (diag (first - second))).1
    have hi' := (abs_le.mp (diag (first + second))).2
    simp only [map_add, map_sub, add_apply, sub_apply, symm second first] at lo hi lo' hi'
    apply abs_le.mpr
    constructor <;> linarith only [lo, hi, lo', hi', scale]
  by_cases hl : left = 0
  · simp [hl]
  by_cases hr : right = 0
  · simp [hr]
  let leftUnit := ‖left‖⁻¹ • left
  let rightUnit := ‖right‖⁻¹ • right
  have lp : 0 < ‖left‖ := norm_pos_iff.mpr hl
  have rp : 0 < ‖right‖ := norm_pos_iff.mpr hr
  have bound := unit leftUnit rightUnit (by simp [leftUnit, norm_smul, lp.ne']) (by simp [rightUnit, norm_smul, rp.ne'])
  have lhs : left = ‖left‖ • leftUnit := by simp [leftUnit, smul_smul, lp.ne']
  have rhs : right = ‖right‖ • rightUnit := by simp [rightUnit, smul_smul, rp.ne']
  conv_lhs => rw [lhs, rhs]
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos lp, abs_of_pos rp]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound rp.le) lp.le]

def change (fiber : Fiber) (base : Vec 3) := hessian (params fiber) base - hessian (params fiber) 0

theorem mixed_change {fiber : Fiber} (budget : fiber.WithinBudget) {base : Vec 3}
    (size : |base 0| ≤ 1 / 2 ^ 23) (slopeBound : ‖tail base‖ ≤ 1 / 120000) (left right : Vec 3) :
    |change fiber base left right| ≤ (790 / 2 ^ 23 + 350 / 120000) * ‖left‖ * ‖right‖ := by
  have baseGood : regularAt (params fiber) base := (stretches_of_budget budget size 0).ne'
  have zeroGood : regularAt (params fiber) 0 := by simp [regularAt, params]
  apply mixed_of_diagonal
  · intro first second
    change hessian _ base _ _ - hessian _ 0 _ _ = _
    rw [hessian_symm baseGood first second, hessian_symm zeroGood first second]; rfl
  · intro ray
    have estimate := FoldedHessianScaledFiber.scaled_fiber fiber budget (base 0) size (tail base) slopeBound 1
      (right_mem_Icc.mpr zero_le_one) (ray 0) (tail ray)
    change |hessian _ base ray ray - hessian _ 0 ray ray| ≤ _
    rw [diagonal baseGood, diagonal zeroGood, ← norm_sq_parts ray]
    rw [show tail (0 : Vec 3) = 0 by ext index; fin_cases index <;> rfl]
    simpa using estimate

end Cartan.FoldedGateJacobiFiber
