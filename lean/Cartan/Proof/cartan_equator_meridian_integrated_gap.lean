import Cartan.Spec.cartan_equator_meridian_integrated_gap

namespace Cartan.Proof

open EquatorChamber

theorem cartan_equator_meridian_integrated_gap : Cartan.Spec.cartan_equator_meridian_integrated_gap := by
  intro gap k test smooth seam
  have angularEnd : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have radialEnd : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  unfold chamberIntegral
  apply intervalIntegral.integral_nonneg radialEnd
  intro beta betaMem
  have radialWeight : 0 ≤ angularWeight k beta := by
    have cosine : 0 ≤ Real.cos beta :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [betaMem.1], betaMem.2⟩
    exact mul_nonneg (sq_nonneg _) (pow_nonneg cosine _)
  have sliceSmooth : ContDiff ℝ 1 (test beta) :=
    smooth.comp (contDiff_const.prodMk contDiff_id)
  have radialDeriv (angle : ℝ) : derivAxis 0 test beta angle =
      fderiv ℝ (Function.uncurry test) (beta, angle) ((1 : ℝ), (0 : ℝ)) := by
    simpa only [derivAxis, ite_eq_left rfl, if_true, Function.comp_def, Function.uncurry, id_eq] using
      ((smooth.differentiable (by decide) (beta, angle)).hasFDerivAt.comp_hasDerivAt beta
        ((hasDerivAt_id beta).prodMk (hasDerivAt_const beta angle))).deriv
  have radialContinuous : Continuous (derivAxis 0 test beta) := by
    change Continuous (fun angle => derivAxis 0 test beta angle)
    simp only [radialDeriv]
    exact ((smooth.continuous_fderiv (by decide)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have angularContinuous : Continuous (derivAxis 1 test beta) := by
    change Continuous (fun angle => derivAxis 1 test beta angle)
    simpa only [derivAxis, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      sliceSmooth.continuous_deriv_one
  let lower : ℝ → ℝ := fun angle => Real.cos (3 * angle) *
    ((deriv (test beta) angle) ^ 2 - 18 * test beta angle ^ 2)
  let upper : ℝ → ℝ := fun angle => Real.cos (3 * angle) *
    ((Real.sin beta * derivAxis 0 test beta angle - Real.cos beta * test beta angle) ^ 2 +
      (derivAxis 1 test beta angle) ^ 2 - 4 * test beta angle ^ 2)
  have weightContinuous : Continuous (fun angle : ℝ => Real.cos (3 * angle)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have lowerContinuous : Continuous lower := weightContinuous.mul
    ((sliceSmooth.continuous_deriv_one.pow 2).sub (continuous_const.mul (sliceSmooth.continuous.pow 2)))
  have upperContinuous : Continuous upper := weightContinuous.mul
    (((((continuous_const.mul radialContinuous).sub (continuous_const.mul sliceSmooth.continuous)).pow 2).add
      (angularContinuous.pow 2)).sub (continuous_const.mul (sliceSmooth.continuous.pow 2)))
  have comparison : (∫ angle in (0 : ℝ)..(Real.pi / 6), lower angle) ≤
      ∫ angle in (0 : ℝ)..(Real.pi / 6), upper angle := by
    apply intervalIntegral.integral_mono_on angularEnd
      (lowerContinuous.intervalIntegrable _ _) (upperContinuous.intervalIntegrable _ _)
    intro angle angleMem
    have cosine : 0 ≤ Real.cos (3 * angle) := by
      apply Real.cos_nonneg_of_mem_Icc
      exact ⟨by linarith [angleMem.1, Real.pi_pos], by linarith [angleMem.2]⟩
    unfold lower upper
    apply mul_le_mul_of_nonneg_left _ cosine
    have angularDeriv : derivAxis 1 test beta angle = deriv (test beta) angle := by
      simp only [derivAxis, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rw [angularDeriv]
    nlinarith [sq_nonneg (Real.sin beta * derivAxis 0 test beta angle - Real.cos beta * test beta angle),
      sq_nonneg (test beta angle)]
  have factor : squareDensity k test beta = fun angle => angularWeight k beta * upper angle := by
    funext angle
    exact mul_assoc _ _ _
  rw [factor]
  rw [intervalIntegral.integral_const_mul]
  exact mul_nonneg radialWeight ((gap (test beta) sliceSmooth (seam beta)).trans comparison)

end Cartan.Proof
