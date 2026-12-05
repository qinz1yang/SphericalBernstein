import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set MeasureTheory

namespace Cartan.RoundMeridianCalibration

open PhysicalChamberForms

theorem source_integrable (dim : ℕ) :
    IntegrableOn (fun site : ℝ × ℝ => sourceDensity dim site.1 site.2) chamber := by
  have cont : Continuous (fun site : ℝ × ℝ => sourceDensity dim site.1 site.2) := by
    unfold sourceDensity
    fun_prop
  have finite : IntegrableOn _ (Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6)) :=
    cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact finite.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem angle_integral : (∫ label in (0 : ℝ)..Real.pi / 6, Real.cos (3 * label)) = 1 / 3 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (3 : ℝ) ≠ 0), integral_cos,
    show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring]
  norm_num

private theorem radial_integral (order : ℕ) :
    (∫ beta in (0 : ℝ)..Real.pi / 2, Real.sin beta ^ 4 * Real.cos beta ^ (2 * order + 1)) =
      ∫ radius in (0 : ℝ)..1, radius ^ 4 * (1 - radius ^ 2) ^ order := by
  simpa only [Real.sin_zero, Real.sin_pi_div_two] using
    integral_sin_pow_mul_cos_pow_odd (a := 0) (b := Real.pi / 2) 4 order

theorem source_integral (dim : ℕ) (rows : dim = 4 ∨ dim = 6) :
    chamberIntegral (sourceDensity dim) = (if dim = 4 then 2 / 105 else 8 / 945) := by
  simp only [chamberIntegral, sourceDensity, intervalIntegral.integral_const_mul, angle_integral,
    intervalIntegral.integral_mul_const]
  have power (degree : ℕ) : IntervalIntegrable (fun radius : ℝ => radius ^ degree) volume 0 1 :=
    (continuous_id.pow degree).intervalIntegrable ..
  have middle : IntervalIntegrable (fun radius : ℝ => 2 * radius ^ 6) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable ..
  rcases rows with rfl | rfl
  · rw [radial_integral 1]
    have poly : (fun radius : ℝ => radius ^ 4 * (1 - radius ^ 2) ^ 1) =
        (fun radius => radius ^ 4 - radius ^ 6) := by funext radius; ring
    rw [poly, intervalIntegral.integral_sub (power 4) (power 6)]
    norm_num
  · rw [radial_integral 2]
    have poly : (fun radius : ℝ => radius ^ 4 * (1 - radius ^ 2) ^ 2) =
        (fun radius => radius ^ 4 - 2 * radius ^ 6 + radius ^ 8) := by funext radius; ring
    rw [poly, intervalIntegral.integral_add ((power 4).sub middle) (power 8),
      intervalIntegral.integral_sub (power 4) middle, intervalIntegral.integral_const_mul]
    norm_num

end Cartan.RoundMeridianCalibration
