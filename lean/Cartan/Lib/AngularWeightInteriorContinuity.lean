import Cartan.Lib.AngularForcingMeasure

noncomputable section

open Set Cartan.Axial

namespace Cartan.AngularWeightInteriorContinuity

private theorem radial_base_pos {scale height : ℝ} (nonneg : 0 ≤ scale) (band : height ∈ Ioo 0 1) :
    0 < 1 + scale * (height⁻¹ ^ 2 - 1) := by
  have inverse := (one_le_inv₀ band.1).mpr band.2.le
  have radial : 0 ≤ height⁻¹ ^ 2 - 1 := by nlinarith [sq_nonneg (height⁻¹ - 1)]
  linarith [mul_nonneg nonneg radial]

theorem weight_nonneg {scale height : ℝ} (component : ℝ) (nonneg : 0 ≤ scale) (band : height ∈ Ioo 0 1) :
    0 ≤ compactWeight scale height component := by
  unfold compactWeight normalLength
  split_ifs
  · positivity
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (Real.rpow_nonneg (radial_base_pos nonneg band).le _)

theorem weight_continuousAt {source : Type*} [TopologicalSpace source] {base : source}
    {height component : source → ℝ} {scale : ℝ} (nonneg : 0 ≤ scale) (band : height base ∈ Ioo 0 1)
    (heightCont : ContinuousAt height base) (componentCont : ContinuousAt component base) :
    ContinuousAt (fun site => compactWeight scale (height site) (component site)) base := by
  have invCont := heightCont.inv₀ band.1.ne'
  have radial := (invCont.pow 2).sub (continuousAt_const (y := (1 : ℝ)))
  have coefficient : ContinuousAt (fun site => normalLength scale (component site) * (height site)⁻¹ ^ 6) base := by
    unfold normalLength
    fun_prop (disch := exact band.1.ne')
  unfold compactWeight
  by_cases zero : scale = 0
  · simp only [if_pos zero]
    exact coefficient.mul (Real.continuous_exp.continuousAt.comp
      (((continuousAt_const (y := (-3 : ℝ))).mul radial).div_const 2))
  · simp only [if_neg zero]
    apply coefficient.mul
    apply ContinuousAt.rpow_const ((continuousAt_const (y := (1 : ℝ))).add
      ((continuousAt_const (y := scale)).mul radial))
    exact Or.inl (radial_base_pos nonneg band).ne'

end Cartan.AngularWeightInteriorContinuity
