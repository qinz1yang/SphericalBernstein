import Cartan.Spec.cartan_equator_meridian_radial_square

open MeasureTheory Set Cartan.EquatorChamber

namespace Cartan.Proof

private theorem radialSlice {test : Field ℝ} (smooth : ContDiff ℝ 1 (Function.uncurry test))
    (beta angle : ℝ) : HasDerivAt (fun arg => test arg angle)
      (fderiv ℝ (Function.uncurry test) (beta, angle) (1, 0)) beta :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry test) (f := fun arg : ℝ => (arg, angle))
    beta (smooth.differentiable (by decide) (beta, angle)).hasFDerivAt
    ((hasDerivAt_id beta).prodMk (hasDerivAt_const beta angle))

private theorem angularSlice {test : Field ℝ} (smooth : ContDiff ℝ 1 (Function.uncurry test))
    (beta angle : ℝ) : HasDerivAt (test beta)
      (fderiv ℝ (Function.uncurry test) (beta, angle) (0, 1)) angle :=
  ((smooth.differentiable (by decide) (beta, angle)).hasFDerivAt).comp_hasDerivAt angle
    ((hasDerivAt_const angle beta).prodMk (hasDerivAt_id angle))

private theorem continuousDensities (dim : ℕ) {test : Field ℝ}
    (smooth : ContDiff ℝ 1 (Function.uncurry test)) :
    Continuous (Function.uncurry (physicalDensity dim test)) ∧
    Continuous (Function.uncurry (squareDensity dim test)) := by
  have values : Continuous (fun point : ℝ × ℝ => test point.1 point.2) := smooth.continuous
  have direction (vec : ℝ × ℝ) :
      Continuous (fun point => fderiv ℝ (Function.uncurry test) point vec) :=
    (smooth.continuous_fderiv (by decide)).clm_apply continuous_const
  have radial : Continuous (fun point : ℝ × ℝ => derivAxis 0 test point.1 point.2) := by
    exact (direction (1, 0)).congr fun point => (radialSlice smooth point.1 point.2).deriv.symm
  have angular : Continuous (fun point : ℝ × ℝ => derivAxis 1 test point.1 point.2) := by
    exact (direction (0, 1)).congr fun point => (angularSlice smooth point.1 point.2).deriv.symm
  have sine := Real.continuous_sin.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cosine := Real.continuous_cos.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have weight : Continuous (fun point : ℝ × ℝ => angularWeight dim point.1 * Real.cos (3 * point.2)) :=
    (((sine.pow 2).mul (cosine.pow (dim - 1))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
  exact ⟨weight.mul (((sine.pow 2).mul ((radial.pow 2).sub (continuous_const.mul
    (values.pow 2)))).add (angular.pow 2)), weight.mul
    (((((sine.mul radial).sub (cosine.mul values)).pow 2).add (angular.pow 2)).sub
      (continuous_const.mul (values.pow 2)))⟩

private theorem radialFluxDerivative {dim : ℕ} (hdim : 2 ≤ dim) {test : Field ℝ}
    (smooth : ContDiff ℝ 1 (Function.uncurry test)) (angle beta : ℝ) :
    HasDerivAt (fun arg => Real.cos (3 * angle) *
      (Real.sin arg ^ 3 * Real.cos arg ^ dim * test arg angle ^ 2))
      (physicalDensity dim test beta angle - squareDensity dim test beta angle) beta := by
  have slope : HasDerivAt (fun arg => test arg angle) (derivAxis 0 test beta angle) beta :=
    (radialSlice smooth beta angle).differentiableAt.hasDerivAt
  have cosPower : Real.cos beta ^ dim = Real.cos beta ^ (dim - 1) * Real.cos beta := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ dim)]
  apply (((((Real.hasDerivAt_sin beta).fun_pow 3).fun_mul
    ((Real.hasDerivAt_cos beta).fun_pow dim)).fun_mul (slope.fun_pow 2)).const_mul
      (Real.cos (3 * angle))).congr_deriv
  simp only [physicalDensity, squareDensity, angularWeight, cosPower, Nat.reduceSub,
    Nat.cast_ofNat, pow_one]
  linear_combination 4 * Real.sin beta ^ 2 * Real.cos beta ^ (dim - 1) *
    Real.cos (3 * angle) * test beta angle ^ 2 * Real.sin_sq_add_cos_sq beta

private theorem swapChamber {density : Field ℝ} (cont : Continuous (Function.uncurry density)) :
    chamberIntegral density = ∫ angle in (0 : ℝ)..(Real.pi / 6),
      ∫ beta in (0 : ℝ)..(Real.pi / 2), density beta angle := by
  apply intervalIntegral_intervalIntegral_swap
  exact (ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    cont.continuousOn).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem cartan_equator_meridian_radial_square : Cartan.Spec.cartan_equator_meridian_radial_square := by
  intro dim hdim test smooth
  obtain ⟨phys, square⟩ := continuousDensities dim smooth
  rw [swapChamber phys, swapChamber square]
  apply intervalIntegral.integral_congr
  intro angle _
  have slice {density : Field ℝ} (cont : Continuous (Function.uncurry density)) :
      Continuous (fun beta => density beta angle) :=
    cont.comp (continuous_id.prodMk continuous_const)
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub ((slice phys).intervalIntegrable _ _)
    ((slice square).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun beta _ =>
    radialFluxDerivative hdim smooth angle beta) (((slice phys).sub (slice square)).intervalIntegrable _ _)]
  simp [zero_pow (by omega : dim ≠ 0)]

end Cartan.Proof
