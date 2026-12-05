import Cartan.Lib.FoldedHessianScaledFiber

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedMixedFiberDifferential

open FoldedChamberHessianFiber

abbrev Jet := ℝ × Vec 2
abbrev Coeff := (Fin 4 → ℝ) × ℝ × ℝ
abbrev Input := Coeff × Jet

def coeff (fiber : Fiber) : Coeff := (fiber.curv, fiber.speed, fiber.gradient)

def density (input : Input) : ℝ :=
  (Fiber.mk input.1.1 input.1.2.1 input.1.2.2).density input.2.1 input.2.2

def first (input : Input) (direction : Jet) : ℝ := fderiv ℝ density input (0, direction)

def mixed (input : Input) (speed test : Jet) : ℝ :=
  fderiv ℝ (fderiv ℝ density) input (0, speed) (0, test)

def jetSq (direction : Jet) : ℝ := direction.1 ^ 2 + ‖direction.2‖ ^ 2

abbrev budget : ℝ := 791 / 2 ^ 23 + 351 / 120000

def Nonsingular (input : Input) : Prop :=
  Real.cos input.2.1 - input.1.1 0 * Real.sin input.2.1 ≠ 0

theorem smooth {input : Input} (valid : Nonsingular input) : ContDiffAt ℝ 2 density input := by
  let stretch := fun (arg : Input) (index : Fin 4) => Real.cos arg.2.1 - arg.1.1 index * Real.sin arg.2.1
  let ratio := fun arg : Input => Real.sqrt (1 + arg.1.2.1 ^ 2)
  have st (index : Fin 4) : ContDiff ℝ 2 (fun arg => stretch arg index) := by dsimp [stretch]; fun_prop
  have rat : ContDiffAt ℝ 2 ratio input := by dsimp [ratio]; fun_prop (disch := positivity)
  have coord (index : Fin 2) : ContDiffAt ℝ 2 (fun arg : Input => arg.2.2 index) input :=
    (((contDiff_piLp 2).mp (show ContDiff ℝ 2 (fun arg : Input => arg.2.2) by fun_prop)) index).contDiffAt
  have mer := (coord 0).div (st 0).contDiffAt valid
  have normal := (show ContDiffAt ℝ 2 (fun arg : Input => arg.1.2.1) input by fun_prop).add (rat.mul (coord 1))
  have tilt := (show ContDiffAt ℝ 2 (fun arg : Input => Real.sin arg.2.1 * arg.1.2.2) input by fun_prop).mul mer
  change ContDiffAt ℝ 2 (fun arg => (∏ index, stretch arg index) * Real.sqrt
    (1 + (arg.2.2 0 / stretch arg 0) ^ 2 + (arg.1.2.1 + ratio arg * arg.2.2 1 +
      Real.sin arg.2.1 * arg.1.2.2 * (arg.2.2 0 / stretch arg 0)) ^ 2) / ratio arg) input
  apply ContDiffAt.div _ rat (Real.sqrt_pos.mpr (by positivity)).ne'
  apply ContDiffAt.mul (by fun_prop)
  exact ((contDiffAt_const.add (mer.pow 2)).add ((normal.add tilt).pow 2)).sqrt (by positivity)

private theorem line (data : Coeff) (base speed : Jet) (amp : ℝ) :
    HasDerivAt (fun time : ℝ => (data, base + time • speed)) ((0, speed) : Input) amp := by
  simpa using (hasDerivAt_const amp data).prodMk
    (((hasDerivAt_id' amp).smul_const speed).const_add base)

theorem along {data : Coeff} {base speed : Jet} {amp : ℝ}
    (valid : Nonsingular (data, base + amp • speed)) :
    HasDerivAt (fun time => density (data, base + time • speed))
      (first (data, base + amp • speed) speed) amp := by
  exact ((smooth valid).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (l := density) (f := fun time : ℝ => (data, base + time • speed)) amp (line data base speed amp)

theorem first_along {data : Coeff} {base speed : Jet} (test : Jet) {amp : ℝ}
    (valid : Nonsingular (data, base + amp • speed)) :
    HasDerivAt (fun time => first (data, base + time • speed) test)
      (mixed (data, base + amp • speed) speed test) amp := by
  have grad := ((smooth valid).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have rule := (grad.hasFDerivAt.comp_hasDerivAt (l := fderiv ℝ density)
    (f := fun time : ℝ => (data, base + time • speed)) amp (line data base speed amp)).clm_apply
    (hasDerivAt_const amp ((0, test) : Input))
  simpa only [ContinuousLinearMap.map_zero, zero_add, add_zero, Function.comp_def, first, mixed] using rule

theorem diagonal (fiber : Fiber) (base dir : Jet) (valid : Nonsingular (coeff fiber, base)) :
    mixed (coeff fiber, base) dir dir = fiber.hessian base.1 base.2 dir.1 dir.2 := by
  let path := fun amp : ℝ => density (coeff fiber, base + amp • dir)
  have live : ∀ᶠ amp : ℝ in 𝓝 0, Nonsingular (coeff fiber, base + amp • dir) := by
    have cont : Continuous (fun amp : ℝ => Real.cos (base.1 + amp * dir.1) - fiber.curv 0 * Real.sin (base.1 + amp * dir.1)) := by fun_prop
    exact cont.continuousAt.eventually_ne (by simpa [Nonsingular, coeff] using valid)
  have eqn : deriv path =ᶠ[𝓝 0] fun amp => first (coeff fiber, base + amp • dir) dir :=
    live.mono fun _ ha => (along ha).deriv
  have rule := first_along (data := coeff fiber) (base := base) (speed := dir) dir (amp := 0) (by simpa using valid)
  change _ = deriv (deriv path) 0
  rw [eqn.deriv_eq, rule.deriv, zero_smul, add_zero]

theorem stretched {fiber : Fiber} (box : fiber.WithinBudget) {angle : ℝ} (small : |angle| ≤ 1 / 1000)
    (index : Fin 4) : 0 < Real.cos angle - fiber.curv index * Real.sin angle := by
  have single := Finset.single_le_sum (fun (idx : Fin 4) (_ : idx ∈ Finset.univ) => sq_nonneg (fiber.curv idx))
    (Finset.mem_univ index)
  have curv : |fiber.curv index| ≤ 6 := abs_le_of_sq_le_sq ((single.trans box.1).trans (by norm_num)) (by norm_num)
  have prod := mul_le_mul curv (Real.abs_sin_le_abs.trans small) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
  have sqangle := (sq_le_sq₀ (abs_nonneg angle) (by norm_num : (0 : ℝ) ≤ 1 / 1000)).2 small
  rw [sq_abs] at sqangle
  rw [← abs_mul] at prod
  linarith [Real.one_sub_sq_div_two_le_cos (x := angle), (le_abs_self _).trans prod]

theorem polar_bound (fiber : Fiber) (box : fiber.WithinBudget) (base speed test : Jet)
    (height : |base.1| ≤ 1 / 2 ^ 23) (slope : ‖base.2‖ ≤ 1 / 120000) (scale : ℝ) :
    |2 * scale * (mixed (coeff fiber, base) speed test - mixed (coeff fiber, 0) speed test)| ≤
      budget * (jetSq speed + scale ^ 2 * jetSq test) := by
  let start : Input := (coeff fiber, 0)
  let stop : Input := (coeff fiber, base)
  let form := fderiv ℝ (fderiv ℝ density) stop - fderiv ℝ (fderiv ℝ density) start
  let lift := fun dir : Jet => ((0, dir) : Input)
  have startOK : Nonsingular start := by simp [Nonsingular, start]
  have stopOK : Nonsingular stop := (stretched box (height.trans (by norm_num)) 0).ne'
  have sym (left right : Input) : form left right = form right left := by
    simp only [form, ContinuousLinearMap.sub_apply]
    rw [((smooth stopOK).isSymmSndFDerivAt (by norm_num)).eq left right,
      ((smooth startOK).isSymmSndFDerivAt (by norm_num)).eq left right]
  have diag (dir : Jet) : |form (lift dir) (lift dir)| ≤ budget * jetSq dir := by
    change |mixed (coeff fiber, base) dir dir - mixed (coeff fiber, 0) dir dir| ≤ _
    rw [diagonal _ _ _ stopOK, diagonal _ _ _ startOK]
    have bound := FoldedHessianScaledFiber.scaled_fiber fiber box base.1 height base.2 slope 1
      (by constructor <;> norm_num) dir.1 dir.2
    simp only [one_mul, one_smul] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  let scaled := scale • test
  have pol : form (lift (speed + scaled)) (lift (speed + scaled)) -
      form (lift (speed - scaled)) (lift (speed - scaled)) = 4 * scale * form (lift speed) (lift test) := by
    have plus : lift (speed + scaled) = lift speed + scale • lift test := by ext <;> simp [lift, scaled]
    have minus : lift (speed - scaled) = lift speed - scale • lift test := by ext <;> simp [lift, scaled]
    rw [plus, minus]
    simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, sym (lift test) (lift speed)]
    ring
  have par : jetSq (speed + scaled) + jetSq (speed - scaled) = 2 * (jetSq speed + scale ^ 2 * jetSq test) := by
    simp only [jetSq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, norm_add_sq_real, norm_sub_sq_real,
      scaled, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul]
    ring
  have total := (abs_sub _ _).trans (add_le_add (diag (speed + scaled)) (diag (speed - scaled)))
  rw [pol, ← mul_add, par, show (4 : ℝ) * scale * form (lift speed) (lift test) =
      2 * (2 * scale * form (lift speed) (lift test)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at total
  change |2 * scale * form (lift speed) (lift test)| ≤ _
  linarith only [total]

end Cartan.FoldedMixedFiberDifferential
