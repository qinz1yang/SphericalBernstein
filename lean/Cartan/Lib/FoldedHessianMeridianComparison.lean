import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

namespace Cartan.FoldedHessianMeridianComparison

open Set Filter Topology FoldedHessianMeridianJet FoldedChamberHessianFiber

abbrev Data := Fin 5 → ℝ

def rate (data : Data) := Real.sqrt (1 + data 2 ^ 2)

def errors (before after : Data) : Fin 7 → ℝ :=
  ![after 3 - before 3, after 2 - before 2, after 4 - before 4,
    after 0 * rate after / (before 0 * rate before) - 1, before 0 / after 0 - 1,
    (before 1 - after 1) * before 0 / rate after, rate before / rate after - 1]

theorem rate_pos (data : Data) : 0 < rate data := Real.sqrt_pos.mpr (by positivity)

theorem errors_self {data : Data} (pos : 0 < data 0) : errors data data = 0 := by
  have hp := rate_pos data
  ext index
  fin_cases index <;> simp [errors, pos.ne', hp.ne']

theorem errors_continuous {data : Data} (pos : 0 < data 0) : ContinuousAt (Function.uncurry errors) (data,data) := by
  have nz := (rate_pos data).ne'
  have rateCont : Continuous rate := by unfold rate; fun_prop
  apply continuousAt_pi.mpr
  intro index
  fin_cases index <;> simp only [Function.uncurry,errors] <;>
    first | fun_prop (disch := first | exact pos.ne' | exact nz | exact mul_ne_zero pos.ne' nz)

def Good (ref actual : Field (Vec 3)) (param eps : ℝ) (site : Site) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry actual) site ∧ ‖actual site.1 site.2‖ = 1 ∧
    0 < entries actual param site 0 ∧ ∀ index, |errors (entries ref param site) (entries actual param site) index| ≤ eps

theorem small_errors {Space : Type*} [TopologicalSpace Space] {origin : Space} {before after : Space → Data}
    {eps : ℝ} (he : 0 < eps) (hb : ContinuousAt before origin) (ha : ContinuousAt after origin)
    (same : before origin = after origin) (pos : 0 < after origin 0) :
    ∀ᶠ arg in 𝓝 origin, ‖errors (before arg) (after arg)‖ < eps := by
  have cc : ContinuousAt (Function.uncurry errors) (before origin,after origin) := same.symm ▸ errors_continuous (same.symm ▸ pos)
  have total := cc.comp (f := fun arg => (before arg,after arg)) (hb.prodMk ha)
  apply total.norm.eventually_lt continuousAt_const
  simpa only [Function.comp_apply,Function.uncurry,same,errors_self pos,norm_zero] using he

theorem slope_error {old new : Slice} {eps : ℝ} (he : 0 ≤ eps) (length : old.length ≠ 0)
    (lengthNew : new.length ≠ 0)
    (hxx : |old.length / new.length - 1| ≤ eps)
    (hzx : |(old.drift - new.drift) * old.length / √(1 + new.speed ^ 2)| ≤ eps)
    (hzz : |√(1 + old.speed ^ 2) / √(1 + new.speed ^ 2) - 1| ≤ eps) (time angle : ℝ) :
    ‖normalizedSlope new time angle - normalizedSlope old time angle‖ ≤ 3 * eps * ‖normalizedSlope old time angle‖ := by
  let before := normalizedSlope old time angle
  let after := normalizedSlope new time angle
  let xx := old.length / new.length - 1
  let zx := (old.drift - new.drift) * old.length / √(1 + new.speed ^ 2)
  let zz := √(1 + old.speed ^ 2) / √(1 + new.speed ^ 2) - 1
  have oldPos : 0 < √(1 + old.speed ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have newPos : 0 < √(1 + new.speed ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have row₀ : (after - before) 0 = xx * before 0 := by
    dsimp [xx,after,before,normalizedSlope]; field_simp [length,lengthNew]
  have row₁ : (after - before) 1 = zx * before 0 + zz * before 1 := by
    dsimp [zx,zz,after,before,normalizedSlope]; field_simp [length,oldPos.ne',newPos.ne']; ring
  have entry (idx : Fin 2) (coeff : ℝ) (hc : |coeff| ≤ eps) : |coeff * before idx| ≤ eps * ‖before‖ := by
    rw [abs_mul]; exact mul_le_mul hc (PiLp.norm_apply_le before idx) (abs_nonneg _) he
  have small₀ : |(after - before) 0| ≤ eps * ‖before‖ := row₀ ▸ entry 0 xx hxx
  have small₁ : |(after - before) 1| ≤ 2 * (eps * ‖before‖) := by
    rw [row₁]; linarith only [abs_add_le (zx * before 0) (zz * before 1), entry 0 zx hzx, entry 1 zz hzz]
  have s₀ := sq_le_sq' (abs_le.mp small₀).1 (abs_le.mp small₀).2
  have s₁ := sq_le_sq' (abs_le.mp small₁).1 (abs_le.mp small₁).2
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 3 * eps * ‖before‖ by positivity)).mp
  change ‖after - before‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [s₀,s₁, sq_nonneg (eps * ‖before‖)]

end Cartan.FoldedHessianMeridianComparison
