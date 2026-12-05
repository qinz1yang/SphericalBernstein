import Cartan.Spec.angular_radial_drift_off_zero_and_residue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Filter
open scoped ContDiff Topology

namespace Cartan.Proof

private theorem radialDrift_hyperbolic {param : ℝ} (hparam : 0 < param) :
    Cartan.AngularCylinder.radialDrift param = fun time =>
      (3 / param) * (Real.cosh time / Real.sinh time) -
        (3 / param + 5) * (Real.sinh time / Real.cosh time) := by
  funext time
  by_cases htime : time = 0
  · simp [htime, Cartan.AngularCylinder.radialDrift, Cartan.AngularCylinder.radialVariable,
      hparam.ne']
  have hs := (Real.sinh_ne_zero).2 htime
  have hc := (Real.cosh_pos time).ne'
  have hid := Real.cosh_sq_sub_sinh_sq time
  have hsqrt := Real.sq_sqrt hparam.le
  have hrad : (Real.sqrt param * Real.sinh time) ^ 2 + param =
      (Real.sqrt param * Real.cosh time) ^ 2 := by
    rw [mul_pow, mul_pow, hsqrt]
    linear_combination -param * hid
  simp only [Cartan.AngularCylinder.radialDrift, Cartan.AngularCylinder.radialVariable,
    ite_eq_right hparam.ne', hrad, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg param)
      (Real.cosh_pos time).le)]
  rw [show Real.sqrt param * Real.sinh time * (Real.sqrt param * Real.cosh time) =
      param * Real.sinh time * Real.cosh time by
    calc
      _ = Real.sqrt param ^ 2 * Real.sinh time * Real.cosh time := by ring
      _ = _ := by rw [hsqrt], mul_pow, hsqrt]
  field_simp [hparam.ne', hs, hc]
  linear_combination -3 * hid

theorem angular_radial_drift_off_zero_and_residue :
    Cartan.Spec.angular_radial_drift_off_zero_and_residue := by
  intro param hparam
  rw [radialDrift_hyperbolic hparam]
  constructor
  · intro time htime
    have hs := (Real.sinh_ne_zero).2 htime
    have hc := (Real.cosh_pos time).ne'
    refine ⟨(contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.div
      Real.contDiff_sinh.contDiffAt hs)).sub (contDiffAt_const.mul
      (Real.contDiff_sinh.contDiffAt.div Real.contDiff_cosh.contDiffAt hc)), ?_⟩
    have hfirst := (Real.hasDerivAt_cosh time).div (Real.hasDerivAt_sinh time) hs
    have hsecond := (Real.hasDerivAt_sinh time).div (Real.hasDerivAt_cosh time) hc
    have hdrift := ((hfirst.const_mul (3 / param)).sub (hsecond.const_mul (3 / param + 5))).deriv
    simp only [Pi.div_apply] at hdrift
    change deriv (fun arg => (3 / param) * (Real.cosh arg / Real.sinh arg) -
      (3 / param + 5) * (Real.sinh arg / Real.cosh arg)) time = _ at hdrift
    rw [hdrift]
    have hid := Real.cosh_sq_sub_sinh_sq time
    rw [show Real.sinh time * Real.sinh time - Real.cosh time * Real.cosh time = -1 by
      nlinarith only [hid], show Real.cosh time * Real.cosh time -
      Real.sinh time * Real.sinh time = 1 by nlinarith only [hid]]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))) (by positivity))
  · have hslope : Tendsto (fun time : ℝ => Real.sinh time / time) (𝓝[≠] 0) (𝓝 1) := by
      have heq : slope Real.sinh 0 = fun time => Real.sinh time / time := by
        funext time
        simp [slope_def_field]
      simpa only [heq, Real.cosh_zero] using (Real.hasDerivAt_sinh 0).tendsto_slope
    have hcosh : Tendsto Real.cosh (𝓝[≠] 0) (𝓝 1) := by
      simpa using (Real.continuous_cosh.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hsinh : Tendsto Real.sinh (𝓝[≠] 0) (𝓝 0) := by
      simpa using (Real.continuous_sinh.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have htime : Tendsto (fun time : ℝ => time) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlimit := (hcosh.div hslope one_ne_zero).const_mul (3 / param) |>.sub
      (htime.mul ((hsinh.div hcosh one_ne_zero).const_mul (3 / param + 5)))
    have hlimit' : Tendsto (fun time : ℝ =>
        (3 / param) * (Real.cosh time / (Real.sinh time / time)) -
          time * ((3 / param + 5) * (Real.sinh time / Real.cosh time)))
        (𝓝[≠] 0) (𝓝 (3 / param)) := by simpa using hlimit
    exact hlimit'.congr' (Eventually.of_forall fun time => by
      rw [div_div_eq_mul_div]
      ring)

end Cartan.Proof
