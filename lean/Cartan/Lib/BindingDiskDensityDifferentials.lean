import Cartan.Lib.BindingDiskGraphAlgebra

noncomputable section

open Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskDensityDifferentials

open BindingGateMatrixDisk BindingDiskGraphAlgebra

theorem flux_formula (dim : ℕ) (matrix : Vec 5) (value : ℝ) (slope : Vec 5)
    (inside : 0 < radiusSq matrix value) : flux dim (matrix, value, slope) =
      (volumeWeight dim matrix value / √(lengthSq matrix value slope)) • tilt matrix value slope := by
  have pair := (hasFDerivAt_const (𝕜 := ℝ) value slope).sub (innerSL ℝ matrix).hasFDerivAt
  have sqdiff := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) slope).add
    (hasFDerivAt_id slope).norm_sq).sub (pair.pow 2)
  have pos := lengthSq_pos inside slope
  have hd := (sqdiff.sqrt pos.ne').const_mul (volumeWeight dim matrix value)
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hd using 1 <;> try rfl
  ext direction
  simp [tilt, radialPair, lengthSq, inner_add_left, real_inner_smul_left,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv]
  <;> ring

theorem weight_derivative {dim : ℕ} (large : 3 ≤ dim) {matrix : ℝ → Vec 5} {value : ℝ → ℝ}
    {site : ℝ} {velocity : Vec 5} {speed : ℝ} (hm : HasDerivAt matrix velocity site)
    (hv : HasDerivAt value speed site) (inside : 0 < radiusSq (matrix site) (value site)) :
    HasDerivAt (fun t => volumeWeight dim (matrix t) (value t))
      (-((dim - 2 : ℕ) : ℝ) * volumeWeight dim (matrix site) (value site) /
        radiusSq (matrix site) (value site) * (⟪matrix site, velocity⟫_ℝ + value site * speed)) site := by
  have rad := ((hasDerivAt_const site (1 : ℝ)).sub hm.norm_sq).sub (hv.fun_pow 2)
  have diff := (rad.sqrt inside.ne').fun_pow (dim - 2)
  convert diff using 1 <;> try rfl
  let radicand := radiusSq (matrix site) (value site)
  change -_ * √radicand ^ (dim - 2) / radicand * _ =
    _ * √radicand ^ (dim - 2 - 1) * (_ / (2 * √radicand))
  have pos : 0 < radicand := inside
  obtain ⟨power, hp⟩ : ∃ power, dim - 2 = power + 1 := ⟨dim - 3, by omega⟩
  rw [hp, Nat.add_sub_cancel, pow_succ]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub]
  field_simp [pos.ne', (Real.sqrt_pos.mpr pos).ne']
  ring_nf
  simp only [Real.sq_sqrt pos.le]
  <;> ring

theorem length_derivative {matrix slope : ℝ → Vec 5} {value : ℝ → ℝ} {site : ℝ}
    {velocity change : Vec 5} {speed : ℝ} (hm : HasDerivAt matrix velocity site)
    (hv : HasDerivAt value speed site) (hs : HasDerivAt slope change site)
    (inside : 0 < radiusSq (matrix site) (value site)) :
    HasDerivAt (fun t => √(lengthSq (matrix t) (value t) (slope t)))
      ((⟪slope site, change⟫_ℝ - radialPair (matrix site) (value site) (slope site) *
        (speed - (⟪matrix site, change⟫_ℝ + ⟪velocity, slope site⟫_ℝ))) /
        √(lengthSq (matrix site) (value site) (slope site))) site := by
  have pair := hv.sub (hm.inner ℝ hs)
  have rad := ((hasDerivAt_const site (1 : ℝ)).add hs.norm_sq).sub (pair.fun_pow 2)
  have pos := lengthSq_pos inside (slope site)
  convert rad.sqrt pos.ne' using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_add, radialPair, lengthSq,
    Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  ring

theorem value_formula {dim : ℕ} (large : 3 ≤ dim) (matrix : Vec 5) (value : ℝ) (slope : Vec 5)
    (inside : 0 < radiusSq matrix value) : deriv (fun v => areaDensity dim matrix v slope) value =
    -((dim - 2 : ℕ) : ℝ) * volumeWeight dim matrix value / radiusSq matrix value * value *
      √(lengthSq matrix value slope) - volumeWeight dim matrix value * radialPair matrix value slope /
      √(lengthSq matrix value slope) := by
  have weight := weight_derivative large (hasDerivAt_const value matrix) (hasDerivAt_id value) inside
  have length := length_derivative (hasDerivAt_const value matrix) (hasDerivAt_id value)
    (hasDerivAt_const value slope) inside
  convert (weight.mul length).deriv using 1 <;> try rfl
  simp only [id_eq, inner_zero_right, inner_zero_left, zero_add, add_zero, sub_zero, mul_one, zero_sub]
  ring

theorem smooth_gradient {height : Vec 5 → ℝ} {matrix : Vec 5} (reg : ContDiffAt ℝ ∞ height matrix) :
    ContDiffAt ℝ ∞ (gradient height) matrix :=
  (InnerProductSpace.toDual ℝ (Vec 5)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp matrix
    (reg.fderiv_right (m := ∞) (by simp))

end Cartan.BindingDiskDensityDifferentials
