import Cartan.Spec.angular_compact_weight_euler_scalar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Cartan.Proof

open Cartan.Axial Cartan.AngularResidual Filter
open scoped Topology

private noncomputable def eulerRadial (scale height : ℝ) : ℝ :=
  height⁻¹ ^ 6 *
    (if scale = 0 then Real.exp (-3 * (height⁻¹ ^ 2 - 1) / 2)
      else (1 + scale * (height⁻¹ ^ 2 - 1)) ^ (-3 - 3 / (2 * scale)))

private theorem eulerWeight (scale height component : ℝ) :
    compactWeight scale height component = normalLength scale component * eulerRadial scale height := by
  unfold compactWeight eulerRadial
  rw [mul_assoc]

private theorem eulerRadial_deriv {scale height : ℝ} (hs : scale ∈ Set.Icc 0 1)
    (hh : 0 < height) :
    HasDerivAt (eulerRadial scale)
      (eulerRadial scale height *
        (-6 / height + (6 * scale + 3) / (height * (scale + (1 - scale) * height ^ 2)))) height := by
  have hn := hh.ne'
  have invD := hasDerivAt_inv hn
  have sixthD : HasDerivAt (fun radial : ℝ => radial⁻¹ ^ 6)
      (height⁻¹ ^ 6 * (-6 / height)) height := by
    convert invD.pow 6 using 1
    change height⁻¹ ^ 6 * (-6 / height) = 6 * height⁻¹ ^ 5 * (-(height ^ 2)⁻¹)
    simp only [← inv_pow]
    field_simp
    <;> ring
  have radialD : HasDerivAt (fun radial : ℝ => radial⁻¹ ^ 2 - 1) (-2 / height ^ 3) height := by
    convert (invD.pow 2).sub_const 1 using 1
    change -2 / height ^ 3 = 2 * height⁻¹ ^ 1 * (-(height ^ 2)⁻¹)
    simp only [← inv_pow]
    field_simp
    <;> ring
  by_cases hz : scale = 0
  · subst scale
    have branch : eulerRadial 0 = fun radial => radial⁻¹ ^ 6 * Real.exp (-3 * (radial⁻¹ ^ 2 - 1) / 2) := by
      funext radial
      simp [eulerRadial]
    rw [branch]
    simp only [mul_zero, zero_add, sub_zero, one_mul]
    convert sixthD.mul (((radialD.const_mul (-3)).div_const 2).exp) using 1 <;> try rfl
    field_simp
    <;> ring
  · let base (radial : ℝ) := 1 + scale * (radial⁻¹ ^ 2 - 1)
    let exponent : ℝ := -3 - 3 / (2 * scale)
    let factor : ℝ := scale + (1 - scale) * height ^ 2
    have factor_pos : 0 < factor :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_ne hs.1 (Ne.symm hz))
        (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))
    have base_eq : base height = factor / height ^ 2 := by
      dsimp [base, factor]
      field_simp
      <;> ring
    have base_ne : base height ≠ 0 := by
      rw [base_eq]
      positivity
    have baseD : HasDerivAt base (scale * (-2 / height ^ 3)) height :=
      (radialD.const_mul scale).const_add 1
    have powerD := baseD.rpow_const (p := exponent) (Or.inl base_ne)
    rw [Real.rpow_sub_one base_ne] at powerD
    have coeff : (scale * (-2 / height ^ 3)) * exponent / base height =
        (6 * scale + 3) / (height * factor) := by
      rw [base_eq]
      dsimp [exponent]
      field_simp [factor_pos.ne']
      <;> ring
    have branch : eulerRadial scale = fun radial => radial⁻¹ ^ 6 * base radial ^ exponent := by
      funext radial
      simp [eulerRadial, hz, base, exponent]
    rw [branch]
    change HasDerivAt (fun radial => radial⁻¹ ^ 6 * base radial ^ exponent)
      (height⁻¹ ^ 6 * base height ^ exponent *
        (-6 / height + (6 * scale + 3) / (height * factor))) height
    convert sixthD.mul powerD using 1 <;> try rfl
    rw [← coeff]
    ring

private theorem eulerNormal_deriv {scale component : ℝ}
    (hp : 0 < 1 - (1 - scale) * component ^ 2) :
    HasDerivAt (normalLength scale) (-(1 - scale) * component / normalLength scale component)
      component := by
  have radicandD := (((hasDerivAt_id component).pow 2).const_mul (1 - scale)).const_sub 1
  have len_ne : normalLength scale component ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  convert (Real.hasDerivAt_sqrt hp.ne').comp component radicandD using 1 <;> try rfl
  change -(1 - scale) * component / normalLength scale component =
    (1 / (2 * normalLength scale component)) * -((1 - scale) * (2 * component ^ 1 * 1))
  field_simp

private theorem eulerSlope {scale height component : ℝ}
    (hp : 0 < 1 - (1 - scale) * component ^ 2) :
    componentSlope scale height component =
      (-(1 - scale) * component / normalLength scale component) * eulerRadial scale height := by
  unfold componentSlope
  rw [show compactWeight scale height = fun normal => normalLength scale normal * eulerRadial scale height from
    funext fun normal => eulerWeight scale height normal]
  exact ((eulerNormal_deriv hp).mul_const _).deriv

private theorem eulerSlope_deriv_component {scale height component : ℝ}
    (hp : 0 < 1 - (1 - scale) * component ^ 2) :
    deriv (componentSlope scale height) component =
      (-(1 - scale) / normalLength scale component ^ 3) * eulerRadial scale height := by
  have len_ne : normalLength scale component ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have len_sq : normalLength scale component ^ 2 = 1 - (1 - scale) * component ^ 2 :=
    Real.sq_sqrt hp.le
  have formula : HasDerivAt (fun normal => -(1 - scale) * normal / normalLength scale normal)
      (-(1 - scale) / normalLength scale component ^ 3) component := by
    have raw := ((hasDerivAt_id component).const_mul (-(1 - scale))).div
      (eulerNormal_deriv hp) len_ne
    convert raw using 1 <;> try rfl
    change -(1 - scale) / normalLength scale component ^ 3 =
      (-(1 - scale) * 1 * normalLength scale component -
        (-(1 - scale) * component) * (-(1 - scale) * component / normalLength scale component)) /
        normalLength scale component ^ 2
    calc
      _ = (-(1 - scale) * (normalLength scale component ^ 2 + (1 - scale) * component ^ 2)) /
          normalLength scale component ^ 3 := by rw [len_sq]; ring
      _ = _ := by field_simp; ring
  have near : ∀ᶠ normal : ℝ in 𝓝 component, 0 < 1 - (1 - scale) * normal ^ 2 := by
    have cont : Continuous (fun normal : ℝ => 1 - (1 - scale) * normal ^ 2) := by fun_prop
    exact cont.continuousAt.eventually_const_lt hp
  apply HasDerivAt.deriv
  exact (formula.mul_const (eulerRadial scale height)).congr_of_eventuallyEq
    (near.mono fun _ h => eulerSlope h)

theorem angular_compact_weight_euler_scalar : Cartan.Spec.angular_compact_weight_euler_scalar := by
  intro scale hs height component hh disk meanValue bend
  dsimp only
  have hn : height ≠ 0 := hh.1.ne'
  have hp : 0 < 1 - (1 - scale) * component ^ 2 := by
    have := mul_nonneg hs.1 (sq_nonneg component)
    nlinarith [sq_pos_of_ne_zero hn]
  have len_ne : normalLength scale component ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have len_sq : normalLength scale component ^ 2 = 1 - (1 - scale) * component ^ 2 :=
    Real.sq_sqrt hp.le
  let factor : ℝ := scale + (1 - scale) * height ^ 2
  have factor_ne : factor ≠ 0 := (show 0 < factor by
    dsimp [factor]
    by_cases hz : scale = 0
    · simp [hz, sq_pos_of_ne_zero hn]
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hs.1 (Ne.symm hz))
        (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))).ne'
  let rate := -6 / height + (6 * scale + 3) / (height * factor)
  have radial_balance : factor * rate + 6 * (1 - scale) * height = 3 / height := by
    dsimp [rate]
    field_simp
    dsimp [factor]
    ring
  have weightD : deriv (fun radial => compactWeight scale radial component) height =
      normalLength scale component * (eulerRadial scale height * rate) := by
    simp only [eulerWeight]
    exact ((eulerRadial_deriv hs hh.1).const_mul (normalLength scale component)).deriv
  have slopeD : deriv (fun radial => componentSlope scale radial component) height =
      (-(1 - scale) * component / normalLength scale component) * (eulerRadial scale height * rate) := by
    simp only [eulerSlope hp]
    exact ((eulerRadial_deriv hs hh.1).const_mul _).deriv
  have radial_coeff : component * normalLength scale component + (1 - height ^ 2 - component ^ 2) *
      (-(1 - scale) * component / normalLength scale component) =
        component * factor / normalLength scale component := by
    field_simp
    dsimp [factor]
    linear_combination component * len_sq
  have mean_coeff : component * (-(1 - scale) * component / normalLength scale component) -
      normalLength scale component = -1 / normalLength scale component := by
    field_simp
    linear_combination -len_sq
  rw [weightD, slopeD, eulerSlope_deriv_component hp, eulerSlope hp, eulerWeight]
  rw [← len_sq]
  calc
    _ = ((component * normalLength scale component + (1 - height ^ 2 - component ^ 2) *
          (-(1 - scale) * component / normalLength scale component)) * rate -
        6 * height * (-(1 - scale) * component / normalLength scale component) +
        (component * (-(1 - scale) * component / normalLength scale component) -
          normalLength scale component) * meanValue -
        (-(1 - scale) / normalLength scale component ^ 3) * bend) * eulerRadial scale height := by ring
    _ = (component / normalLength scale component *
        (factor * rate + 6 * (1 - scale) * height) +
        (-1 / normalLength scale component) * meanValue -
        (-(1 - scale) / normalLength scale component ^ 3) * bend) * eulerRadial scale height := by
      rw [radial_coeff, mean_coeff]
      ring
    _ = _ := by rw [radial_balance]; field_simp; ring

end Cartan.Proof
