import Cartan.Lib.MovingWindowForms

noncomputable section

namespace Cartan.CylinderRadialConjugation

open MovingWindowForms

def logMass (param radial : ℝ) : ℝ := -5 * radial + if param = 0 then
  -3 * Real.exp (-2 * radial) / 2 else
  Real.log (1 + param * Real.exp (-2 * radial)) * (-(6 + 3 / param) / 2)

def scale (param ref radial : ℝ) : ℝ := Real.exp ((logMass ref radial - logMass param radial) / 2)

def transport (param ref radial : ℝ) : ℝ := (param - ref) * (6 * Real.exp (2 * radial) - 3) /
  (2 * (Real.exp (2 * radial) + param) * (Real.exp (2 * radial) + ref))

theorem radialMass_eq_exp {param : ℝ} (hparam : 0 ≤ param) (radial : ℝ) :
    radialMass param radial = Real.exp (logMass param radial) := by
  have hb : 0 < 1 + param * Real.exp (-2 * radial) := by positivity
  have hi : (Real.exp (2 * radial))⁻¹ = Real.exp (-2 * radial) := by
    rw [← Real.exp_neg]; congr 1; ring
  unfold radialMass timeWeight timeRate logMass
  by_cases hp : param = 0
  · subst param; simp [Real.exp_add]
  · simp only [hp, ite_false, div_eq_mul_inv param, hi, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring

theorem scale_mass {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (radial : ℝ) :
    radialMass param radial * scale param ref radial ^ 2 = radialMass ref radial := by
  rw [radialMass_eq_exp hparam, radialMass_eq_exp href]
  unfold scale
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem logMass_hasDerivAt {param : ℝ} (hparam : 0 ≤ param) (radial : ℝ) :
    HasDerivAt (logMass param) ((3 + param - 5 * Real.exp (2 * radial)) /
      (Real.exp (2 * radial) + param)) radial := by
  have he : HasDerivAt (fun arg : ℝ => Real.exp (-2 * arg))
      (Real.exp (-2 * radial) * -2) radial := by
    simpa using (((hasDerivAt_id' radial).const_mul (-2)).exp)
  have hi : Real.exp (-2 * radial) = (Real.exp (2 * radial))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hsum : 0 < Real.exp (2 * radial) + param := by positivity
  have hbase : 0 < 1 + param * Real.exp (-2 * radial) := by positivity
  unfold logMass
  by_cases hp : param = 0
  · subst param
    simp only [ite_true, add_zero]
    convert (((hasDerivAt_id' radial).const_mul (-5)).add ((he.const_mul (-3)).div_const 2)) using 1
    rw [hi]
    field_simp
    ring
  · simp only [hp, ite_false]
    convert (((hasDerivAt_id' radial).const_mul (-5)).add
      ((((he.const_mul param).const_add 1).log hbase.ne').mul_const (-(6 + 3 / param) / 2))) using 1
    rw [hi] at hbase ⊢
    field_simp [hp, hbase.ne', hsum.ne']
    <;> ring

theorem scale_hasDerivAt {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (radial : ℝ) :
    HasDerivAt (scale param ref) (-scale param ref radial * transport param ref radial) radial := by
  have hparam' : 0 < Real.exp (2 * radial) + param := by positivity
  have href' : 0 < Real.exp (2 * radial) + ref := by positivity
  convert (((logMass_hasDerivAt href radial).sub (logMass_hasDerivAt hparam radial)).div_const 2).exp using 1
  · rfl
  unfold scale transport
  simp only [Pi.sub_apply]
  field_simp [hparam'.ne', href'.ne']
  <;> ring

theorem scale_contDiff {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) :
    ContDiff ℝ 1 (scale param ref) := by
  have smooth (val : ℝ) (hval : 0 ≤ val) : ContDiff ℝ 1 (logMass val) := by
    unfold logMass
    by_cases hz : val = 0
    · simp only [hz, ite_true]; fun_prop
    · simp only [hz, ite_false]; fun_prop (disch := intros; positivity)
  exact (((smooth ref href).sub (smooth param hparam)).div_const 2).exp

end Cartan.CylinderRadialConjugation
