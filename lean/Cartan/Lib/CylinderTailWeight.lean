import Cartan.Lib.MovingWindowForms

noncomputable section

open Real

namespace Cartan.CylinderTailWeight

def slope (param radial : ℝ) := (3 - 5 * exp radial ^ 2) / (exp radial ^ 2 + param)

def cutSlope (upper : ℝ) := (3 - 5 * leftCut upper ^ 2) /
  (leftCut upper * √(leftCut upper ^ 2 + upper))

theorem cut_pos (upper : ℝ) : 0 < leftCut upper := by
  unfold leftCut; split <;> norm_num

theorem cut_small (upper : ℝ) : leftCut upper ≤ 11 / 50 := by
  unfold leftCut; split <;> norm_num

theorem exponent_nonneg (upper : ℝ) : 0 ≤ tailExponent upper := by
  unfold tailExponent; split_ifs <;> norm_num

theorem rate_ge_one {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) : 1 ≤ timeRate param radial := by
  unfold timeRate
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

theorem rate_continuous (param : ℝ) : Continuous (timeRate param) := by
  unfold timeRate; fun_prop (disch := intros; positivity)

theorem weight_pos {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) : 0 < timeWeight param radial := by
  unfold timeWeight; dsimp only; split <;> positivity

theorem weight_hasDerivAt {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) :
    HasDerivAt (timeWeight param) (timeWeight param radial * slope param radial) radial := by
  have scale (factor : ℝ) : HasDerivAt (fun x : ℝ => exp (factor * x))
      (exp (factor * radial) * factor) radial := by
    simpa using (((hasDerivAt_id radial).const_mul factor).exp)
  have invEq : exp (-2 * radial) = (exp radial ^ 2)⁻¹ := by
    rw [show -2 * radial = -(radial + radial) by ring, exp_neg, exp_add, pow_two]
  have he := (exp_pos radial).ne'
  by_cases hz : param = 0
  · subst param
    simp only [timeWeight, if_true, slope, add_zero]
    have inner := (((scale (-2)).const_mul (-3)).div_const 2).exp
    convert (scale (-5)).mul inner using 1
    · ext x; simp [timeWeight]
    rw [invEq]; field_simp; ring
  · let base := 1 + param * exp (-2 * radial)
    let power := -(5 + 3 / param) / 2
    have hb : 0 < base := by dsimp [base]; positivity
    have baseD := ((scale (-2)).const_mul param).const_add 1
    have powD := baseD.rpow_const (p := power) (Or.inl hb.ne')
    convert (scale (-5)).mul powD using 1
    · ext x; simp [timeWeight, hz, power]
    simp only [timeWeight, if_neg hz, slope]
    change exp (-5 * radial) * base ^ power * _ = exp (-5 * radial) * (-5) * base ^ power +
      exp (-5 * radial) * ((param * (exp (-2 * radial) * (-2))) * power * base ^ (power - 1))
    rw [Real.rpow_sub_one hb.ne']
    generalize base ^ power = mass
    have den : 0 < exp radial ^ 2 + param := by positivity
    dsimp only [power, base]; rw [invEq]; field_simp <;> ring

theorem weight_continuous {param : ℝ} (hp : 0 ≤ param) : Continuous (timeWeight param) :=
  continuous_iff_continuousAt.mpr fun radial => (weight_hasDerivAt hp radial).continuousAt

theorem mass_continuous {param : ℝ} (hp : 0 ≤ param) : Continuous (MovingWindowForms.radialMass param) :=
  (weight_continuous hp).div (rate_continuous param) fun x => (lt_of_lt_of_le zero_lt_one (rate_ge_one hp x)).ne'

theorem mass_nonneg {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) : 0 ≤ MovingWindowForms.radialMass param radial :=
  div_nonneg (weight_pos hp radial).le (zero_le_one.trans (rate_ge_one hp radial))

theorem mass_rate {param : ℝ} (hp : 0 ≤ param) (radial : ℝ) :
    MovingWindowForms.radialMass param radial * timeRate param radial = timeWeight param radial :=
  div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (rate_ge_one hp radial)).ne'

theorem slope_ge {param upper radial : ℝ} (hp : 0 ≤ param) (hu : param ≤ upper)
    (hcut : exp radial ≤ leftCut upper) : cutSlope upper ≤ timeRate param radial * slope param radial := by
  let q := exp radial
  let cut := leftCut upper
  have hq : 0 < q := exp_pos _
  have hc : 0 < cut := cut_pos _
  have hs : q ^ 2 ≤ cut ^ 2 := by gcongr
  have hn : 0 ≤ 3 - 5 * cut ^ 2 := by
    have hb : cut ≤ 11/50 := cut_small _
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 11/50 + cut by linarith)]
  have hd : 0 < q ^ 2 + param := by positivity
  have hb : q ^ 2 + param ≤ cut ^ 2 + upper := add_le_add hs hu
  have hr : timeRate param radial = √(q ^ 2 + param) / q := by
    unfold timeRate
    rw [show exp (2 * radial) = q^2 by rw [two_mul, exp_add, pow_two]]
    rw [show 1 + param / q^2 = (q^2 + param) / q^2 by field_simp <;> ring,
      Real.sqrt_div hd.le, Real.sqrt_sq hq.le]
  have hroot := Real.sqrt_pos.mpr hd
  have eqn : timeRate param radial * slope param radial = (3 - 5 * q ^ 2) / (q * √(q ^ 2 + param)) := by
    rw [hr]; change √(q^2+param) / q * ((3-5*q^2)/(q^2+param)) = _
    field_simp; linear_combination (3 - 5*q^2) * Real.sq_sqrt hd.le
  rw [eqn]; change (3-5*cut^2)/(cut*√(cut^2+upper)) ≤ _
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) (mul_le_mul hcut (Real.sqrt_le_sqrt hb) hroot.le hc.le)

end Cartan.CylinderTailWeight
