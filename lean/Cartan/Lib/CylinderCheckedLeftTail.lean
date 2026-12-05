import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.CylinderAngularGroundState

noncomputable section

open Set MeasureTheory Real

namespace Cartan.CylinderCheckedLeftTail

open CylinderChamberDensity CylinderTailWeight MovingWindowForms

private theorem differential_bound {mass rate beta cut alpha radial height energy : ℝ}
    (hm : 0 ≤ mass) (ha : 0 ≤ alpha) (hs : cut ≤ rate * beta)
    (reserve : 1/4 * (rate * radial)^2 - alpha/4 * (cut - alpha) * height^2 ≤ energy) :
    -(alpha/4) * (mass*rate*beta*height^2 + mass*rate*(2*height*radial)) ≤ mass*energy := by
  linarith only [mul_le_mul_of_nonneg_left reserve hm,
    mul_nonneg hm (sq_nonneg (rate*radial + alpha*height)),
    mul_nonneg (mul_nonneg (mul_nonneg hm ha) (sub_nonneg.mpr hs)) (sq_nonneg height)]

theorem left_at_angle {moving : MovingData} {param upper : ℝ} (hp : 0 ≤ param) (hu : param ≤ upper)
    (control : coefficientControl moving param (-1/256)) (tails : tailTests moving param upper)
    (test : Folded.chamberTests) {lo z : ℝ} (hl : lo ≤ log (leftCut upper))
    (hz : z ∈ Ioo 0 (π/6)) (vanish : test.val (lo,z) = 0) :
    -(tailExponent upper / 4) * timeWeight param (log (leftCut upper)) *
        (cos (3*z) * test.val (log (leftCut upper),z)^2) ≤
      ∫ x in lo..log (leftCut upper), density moving param (-1/256) test (x,z) := by
  let alpha := tailExponent upper
  let rho := cos (3*z)
  have hρ : 0 ≤ rho := CylinderAngularGroundState.rho_nonneg (Ioo_subset_Icc_self hz)
  let flux := fun x : ℝ => (-(alpha/4)*rho) * (timeWeight param x * test.val (x,z)^2)
  let fluxD := fun x : ℝ => (-(alpha/4)*rho) *
    (timeWeight param x * CylinderTailWeight.slope param x * test.val (x,z)^2 +
      timeWeight param x * (2 * test.val (x,z) * radialD test.val (x,z)))
  have derivative (x : ℝ) : HasDerivAt flux (fluxD x) x := by
    simpa [flux, fluxD, Pi.mul_def] using
      (((weight_hasDerivAt hp x).mul ((radial_hasDerivAt test x z).pow 2)).const_mul (-(alpha/4)*rho))
  have compare (x : ℝ) (hx : x ∈ Ioo lo (log (leftCut upper))) :
      fluxD x ≤ density moving param (-1/256) test (x,z) := by
    have cut := (exp_le_exp.mpr hx.2.le).trans_eq (exp_log (cut_pos upper))
    have certificate := tails x z hz true cut
    let radial := radialD test.val (x,z)
    let angular := angularD test.val (x,z)
    let value := test.val (x,z)
    let rate := timeRate param x
    let energy := (shiftedForm moving param (-1/256) x z).eval ![rate*radial,angular] value
    have reserved : 1/4*(rate*radial)^2 - alpha/4*(cutSlope upper-alpha)*value^2 ≤ energy := by
      simpa only [zero_mul, add_zero] using CylinderTailSquare.physical_reserve
        (shiftedForm moving param (-1/256) x z) (rate_ge_one hp x) (1/4) 0
        (alpha/4*(cutSlope upper-alpha)) certificate.1 certificate.2 (rate*radial) angular value
    have bound := differential_bound (mass_nonneg hp x) (exponent_nonneg upper) (slope_ge hp hu cut) reserved
    rw [mass_rate hp] at bound
    change (-(alpha/4)*rho) * _ ≤ radialMass param x * rho * energy
    linarith only [mul_le_mul_of_nonneg_left bound hρ]
  have continuousFlux := continuous_iff_continuousAt.mpr (fun x => (derivative x).continuousAt)
  have contDensity : Continuous fun x => density moving param (-1/256) test (x,z) :=
    (density_continuous hp control test).comp (continuous_id.prodMk continuous_const)
  have estimate := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hl continuousFlux.continuousOn
    (fun x _ => (derivative x).hasDerivWithinAt) contDensity.integrableOn_Icc compare
  simpa [flux, alpha, rho, vanish, mul_assoc, mul_comm, mul_left_comm] using estimate

theorem left_integral {moving : MovingData} {param upper : ℝ} (hp : 0 ≤ param) (hu : param ≤ upper)
    (control : coefficientControl moving param (-1/256)) (tails : tailTests moving param upper)
    (test : Folded.chamberTests) {lo : ℝ} (hl : lo ≤ log (leftCut upper)) (vanish : ∀ z, test.val (lo,z) = 0) :
    -(tailExponent upper / 4) * timeWeight param (log (leftCut upper)) *
      (∫ z in (0:ℝ)..(π/6), cos (3*z) * test.val (log (leftCut upper),z)^2) ≤
      ∫ x in lo..log (leftCut upper), sliceValue moving param (-1/256) test.val x := by
  let start := log (leftCut upper)
  let integrand := density moving param (-1/256) test
  have hc : Continuous integrand := density_continuous hp control test
  have swap : (∫ x in lo..start, ∫ z in (0:ℝ)..(π/6), integrand (x,z)) =
      ∫ z in (0:ℝ)..(π/6), ∫ x in lo..start, integrand (x,z) := by
    apply intervalIntegral_intervalIntegral_swap
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  simp_rw [slice_eq moving param (-1/256) test]
  rw [swap, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by positivity)
  · have ht := (test_properties test).1.continuous
    exact (continuous_const.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((ht.comp (continuous_const.prodMk continuous_id)).pow 2))).intervalIntegrable ..
  · have hm : Continuous fun z => ∫ x in lo..start, integrand (x,z) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun z x => integrand (x,z))
        (hc.comp continuous_swap) _ _
    exact hm.intervalIntegrable ..
  · intro z hz; exact left_at_angle hp hu control tails test hl hz (vanish z)

end Cartan.CylinderCheckedLeftTail
