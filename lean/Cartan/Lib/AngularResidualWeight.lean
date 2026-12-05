import Cartan.Lib.ReflectedAxialLift

noncomputable section

open Set

namespace Cartan.AngularResidualWeight

open Cartan.Axial

def radialFactor (scale height : ℝ) := compactWeight scale height 0

def lengthSlope (scale component : ℝ) :=
  -(1 - scale) * component / normalLength scale component

theorem compactWeight_factor (scale height component : ℝ) :
    compactWeight scale height component = radialFactor scale height * normalLength scale component := by
  have unit : normalLength scale 0 = 1 := by simp [normalLength]
  simp only [compactWeight, radialFactor, unit, one_mul]
  ring

theorem hasDerivAt_length {scale component : ℝ}
    (positive : 0 < 1 - (1 - scale) * component ^ 2) :
    HasDerivAt (normalLength scale) (lengthSlope scale component) component := by
  have innerDeriv := (((hasDerivAt_id component).pow 2).const_mul (1 - scale)).const_sub 1
  apply (innerDeriv.sqrt positive.ne').congr_deriv
  simp [normalLength, lengthSlope]; ring

theorem hasDerivAt_lengthSlope {scale component : ℝ}
    (positive : 0 < 1 - (1 - scale) * component ^ 2) :
    HasDerivAt (lengthSlope scale) (-(1 - scale) / normalLength scale component ^ 3) component := by
  have length_pos : 0 < normalLength scale component := Real.sqrt_pos.mpr positive
  have length_sq : normalLength scale component ^ 2 = 1 - (1 - scale) * component ^ 2 :=
    Real.sq_sqrt positive.le
  have quotient := ((hasDerivAt_id component).const_mul (-(1 - scale))).div
    (hasDerivAt_length positive) length_pos.ne'
  apply quotient.congr_deriv
  simp only [id_eq, lengthSlope, mul_one]
  field_simp [length_pos.ne']
  linear_combination -(1 - scale) * length_sq

theorem radialDenominator_pos {scale height : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (height_pos : 0 < height) : 0 < scale + (1 - scale) * height ^ 2 := by
  rcases eq_or_lt_of_le scale_mem.1 with zero | pos
  · simp [← zero]
    positivity
  · exact add_pos_of_pos_of_nonneg pos (mul_nonneg (sub_nonneg.mpr scale_mem.2) (sq_nonneg _))

theorem hasDerivAt_radialFactor {scale height : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (height_pos : 0 < height) :
    HasDerivAt (radialFactor scale)
      (radialFactor scale height * (3 / height - 6 * (1 - scale) * height) /
        (scale + (1 - scale) * height ^ 2)) height := by
  have denominator := radialDenominator_pos scale_mem height_pos
  have invDeriv := hasDerivAt_inv height_pos.ne'
  have radialDeriv := ((invDeriv.pow 2).sub_const 1)
  have unit : normalLength scale 0 = 1 := by simp [normalLength]
  by_cases zero : scale = 0
  · subst scale
    unfold radialFactor compactWeight
    simp only [unit, one_mul, ite_true, sub_zero, zero_add]
    have gaussian := (invDeriv.pow 6).mul (((radialDeriv.const_mul (-3)).div_const 2).exp)
    apply gaussian.congr_deriv
    dsimp; field_simp [height_pos.ne']; ring
  · let base := 1 + scale * (height⁻¹ ^ 2 - 1)
    let exponent := -3 - 3 / (2 * scale)
    have base_eq : base = (scale + (1 - scale) * height ^ 2) / height ^ 2 := by
      dsimp [base]; field_simp [height_pos.ne']; ring
    have base_pos : 0 < base := base_eq ▸ div_pos denominator (sq_pos_of_pos height_pos)
    have baseDeriv := (radialDeriv.const_mul scale).const_add 1
    have decay := (Real.hasDerivAt_rpow_const (p := exponent) (Or.inl base_pos.ne')).comp height baseDeriv
    unfold radialFactor compactWeight
    simp only [unit, one_mul, ite_eq_right_iff.mpr (fun hyp => (zero hyp).elim)]
    apply ((invDeriv.pow 6).mul decay).congr_deriv
    symm
    change height⁻¹ ^ 6 * base ^ exponent * _ / _ =
      _ * base ^ exponent + height⁻¹ ^ 6 * (exponent * base ^ (exponent - 1) * _)
    rw [Real.rpow_sub base_pos exponent 1, Real.rpow_one]
    generalize base ^ exponent = weight
    dsimp [exponent]
    rw [base_eq]
    generalize denominator_eq : scale + (1 - scale) * height ^ 2 = divisor at denominator ⊢
    field_simp [height_pos.ne', denominator.ne', zero]
    rw [← denominator_eq]
    ring

theorem radialEquation {scale height : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (height_pos : 0 < height) :
    (scale + (1 - scale) * height ^ 2) * deriv (radialFactor scale) height +
      6 * (1 - scale) * height * radialFactor scale height = 3 / height * radialFactor scale height := by
  rw [(hasDerivAt_radialFactor scale_mem height_pos).deriv]
  field_simp [(radialDenominator_pos scale_mem height_pos).ne', height_pos.ne'] <;> ring

theorem integratedCoefficient {scale height component : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (height_pos : 0 < height) (positive : 0 < 1 - (1 - scale) * component ^ 2)
    (mean bending : ℝ) :
    deriv (radialFactor scale) height * (component * normalLength scale component +
      lengthSlope scale component * (1 - height ^ 2 - component ^ 2)) -
      6 * height * radialFactor scale height * lengthSlope scale component +
      radialFactor scale height * (component * lengthSlope scale component - normalLength scale component) * mean -
      radialFactor scale height * deriv (lengthSlope scale) component * bending =
    -(compactWeight scale height component / normalLength scale component ^ 2) *
      (mean - (1 - scale) / (1 - (1 - scale) * component ^ 2) * bending - 3 * component / height) := by
  have length_pos : 0 < normalLength scale component := Real.sqrt_pos.mpr positive
  have length_sq : normalLength scale component ^ 2 = 1 - (1 - scale) * component ^ 2 :=
    Real.sq_sqrt positive.le
  have radial := radialEquation scale_mem height_pos
  rw [compactWeight_factor, (hasDerivAt_lengthSlope positive).deriv, lengthSlope, ← length_sq]
  set length := normalLength scale component
  set weight := radialFactor scale height
  set rate := deriv (radialFactor scale) height
  have mixed : component * length + -(1 - scale) * component / length *
      (1 - height ^ 2 - component ^ 2) = component * (scale + (1 - scale) * height ^ 2) / length := by
    field_simp [length_pos.ne']; linear_combination component * length_sq
  have trace : component * (-(1 - scale) * component / length) - length = -1 / length := by
    field_simp [length_pos.ne']; linear_combination -length_sq
  rw [mixed, trace]
  field_simp [height_pos.ne', length_pos.ne'] at radial ⊢
  linear_combination (norm := ring_nf) component * length ^ 2 * radial

end Cartan.AngularResidualWeight
