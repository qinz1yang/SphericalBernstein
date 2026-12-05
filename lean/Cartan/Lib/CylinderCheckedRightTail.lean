import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.CylinderAngularGroundState

noncomputable section

open Set MeasureTheory Real
open scoped ContDiff Topology

namespace Cartan.CylinderCheckedRightTail

open CylinderChamberDensity CylinderTailWeight MovingWindowForms

theorem slice_nonneg {moving : MovingData} {param upper : ℝ} (hp : 0 ≤ param)
    (control : coefficientControl moving param (-1/256)) (tails : tailTests moving param upper)
    (test : Folded.chamberTests) {x : ℝ} (hx : log 16 ≤ x) :
    0 ≤ sliceValue moving param (-1/256) test.val x := by
  let height := fun z : ℝ => test.val (x,z)
  have smooth : ContDiff ℝ ∞ height := (test_properties test).1.comp (contDiff_const.prodMk contDiff_id)
  have outside {z : ℝ} (hz : z ∉ Ioo 0 (π / 6)) : (x,z) ∉ tsupport test.val :=
    fun member => hz (((test_properties test).2.2 member).2)
  have seam : height =ᶠ[𝓝 0] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (outside (z := 0) (by simp))).comp_tendsto
      (continuous_const.prodMk continuous_id).continuousAt
  have wall : height (π / 6) = 0 := image_eq_zero_of_notMem_tsupport (f := test.val) (outside (z := π/6) (by simp))
  have mass := mass_nonneg hp x
  have angular := CylinderAngularGroundState.angular_energy smooth seam wall
  let energy := fun z : ℝ => cos (3*z) * (deriv height z^2 - 18 * height z^2)
  have henergy : Continuous energy :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (((smooth.continuous_deriv (by simp)).pow 2).sub (continuous_const.mul (smooth.continuous.pow 2)))
  rw [slice_eq]
  calc
    0 ≤ (radialMass param x / 2) * (∫ z in (0:ℝ)..(π/6), energy z) := mul_nonneg (by positivity) angular
    _ = ∫ z in (0:ℝ)..(π/6), (radialMass param x / 2) * energy z := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) ((continuous_const.mul henergy).intervalIntegrable ..)
        (((density_continuous hp control test).comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
      intro z hz
      have cut : 16 ≤ exp x := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 16)).mp hx
      have cert := tails x z hz false cut
      let radial := timeRate param x * radialD test.val (x,z)
      let angularVel := angularD test.val (x,z)
      let value := test.val (x,z)
      let form := shiftedForm moving param (-1/256) x z
      have lower : (1/2)*angularVel^2 - 9*value^2 ≤ form.eval ![radial,angularVel] value := by
        simpa only [zero_mul, zero_add] using CylinderTailSquare.physical_reserve form (rate_ge_one hp x) 0 (1/2) 9
          cert.1 cert.2 radial angularVel value
      have hrho := CylinderAngularGroundState.rho_nonneg (Ioo_subset_Icc_self hz)
      have derivEq : deriv height z = angularVel := (angular_hasDerivAt test x z).deriv
      change radialMass param x / 2 * (cos (3*z) * (deriv height z^2 - 18*value^2)) ≤
        radialMass param x * cos (3*z) * form.eval ![radial,angularVel] value
      rw [derivEq]
      linarith only [mul_le_mul_of_nonneg_left lower (mul_nonneg mass hrho)]

end Cartan.CylinderCheckedRightTail
