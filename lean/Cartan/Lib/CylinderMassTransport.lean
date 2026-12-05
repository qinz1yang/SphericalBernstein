import Cartan.Lib.MovingWindowForms

noncomputable section

namespace Cartan.CylinderMassTransport

open MovingWindowForms

def logMass (param radial : ℝ) : ℝ :=
  -5 * radial + if param = 0 then -3 * Real.exp (-2 * radial) / 2 else
    -(6 + 3 / param) / 2 * Real.log (1 + param * Real.exp (-2 * radial))

def transport (param ref radial : ℝ) : ℝ :=
  (param - ref) * (6 * Real.exp (2 * radial) - 3) /
    (2 * (Real.exp (2 * radial) + param) * (Real.exp (2 * radial) + ref))

def scale (param ref radial : ℝ) : ℝ := √(radialMass param radial / radialMass ref radial)

private theorem exp_neg_twice (radial : ℝ) : Real.exp (-2 * radial) = (Real.exp (2 * radial))⁻¹ := by
  rw [← Real.exp_neg, neg_mul]

theorem mass_eq_exp {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) :
    radialMass param radial = Real.exp (logMass param radial) := by
  unfold radialMass timeWeight timeRate logMass
  rw [Real.exp_add]
  by_cases hp0 : param = 0
  · simp [hp0]
  have hbase : 0 < 1 + param * Real.exp (-2 * radial) := by positivity
  simp only [if_neg hp0]
  rw [show param / Real.exp (2 * radial) = param * Real.exp (-2 * radial) by
        rw [exp_neg_twice, div_eq_mul_inv], Real.sqrt_eq_rpow,
      mul_div_assoc, ← Real.rpow_sub hbase, Real.rpow_def_of_pos hbase]
  congr 2 <;> ring

theorem mass_pos {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) : 0 < radialMass param radial := by
  rw [mass_eq_exp hp]; exact Real.exp_pos _

theorem hasDerivAt_logMass {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) :
    HasDerivAt (logMass param)
      ((3 + param - 5 * Real.exp (2 * radial)) / (Real.exp (2 * radial) + param)) radial := by
  have hexp := (((hasDerivAt_id radial).const_mul (-2 : ℝ)).exp)
  have hlin := (hasDerivAt_id radial).const_mul (-5 : ℝ)
  have hexp0 := Real.exp_pos (2 * radial)
  have hden : 0 < Real.exp (2 * radial) + param := by positivity
  by_cases hp0 : param = 0
  · subst param
    convert hlin.add ((hexp.const_mul (-3 : ℝ)).div_const 2) using 1
    · funext arg; simp [logMass]
    · simp only [id_eq, exp_neg_twice, add_zero]; field_simp; ring
  · have hbase : 0 < 1 + param * Real.exp (-2 * radial) := by positivity
    convert hlin.add ((((hexp.const_mul param).const_add 1).log hbase.ne').const_mul
      (-(6 + 3 / param) / 2)) using 1
    · funext arg; simp [logMass, hp0]
    · simp only [id_eq, exp_neg_twice]
      field_simp [hp0, hden.ne', (ne_of_gt hexp0)] <;> ring

private theorem scale_exp {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (radial : ℝ) :
    scale param ref radial = Real.exp ((logMass param radial - logMass ref radial) / 2) := by
  unfold scale
  rw [mass_eq_exp hp, mass_eq_exp hr, ← Real.exp_sub, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1; ring

theorem hasDerivAt_scale {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (radial : ℝ) :
    HasDerivAt (scale param ref) (scale param ref radial * transport param ref radial) radial := by
  rw [funext (scale_exp hp hr)]
  convert (((hasDerivAt_logMass hp radial).sub (hasDerivAt_logMass hr radial)).div_const 2).exp using 1
  unfold transport
  simp only [Pi.sub_apply]
  have hpden : 0 < Real.exp (2 * radial) + param := by positivity
  have hrden : 0 < Real.exp (2 * radial) + ref := by positivity
  field_simp [hpden.ne', hrden.ne'] <;> ring

theorem scale_continuous {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) :
    Continuous (scale param ref) := continuous_iff_continuousAt.mpr fun radial =>
  (hasDerivAt_scale hp hr radial).continuousAt

theorem transport_continuous {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) :
    Continuous (transport param ref) := by unfold transport; fun_prop (disch := intros; positivity)

theorem mass_mul_scale_sq {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (radial : ℝ) :
    radialMass ref radial * scale param ref radial ^ 2 = radialMass param radial := by
  rw [scale, Real.sq_sqrt (div_nonneg (mass_pos hp radial).le (mass_pos hr radial).le)]
  field_simp [(mass_pos hr radial).ne']

end Cartan.CylinderMassTransport
