import Mathlib

noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.CylinderAngularGroundState

theorem rho_nonneg {label : ℝ} (hl : label ∈ Icc 0 (π / 6)) : 0 ≤ cos (3 * label) :=
  cos_nonneg_of_mem_Icc ⟨by linarith [hl.1, pi_pos], by linarith [hl.2]⟩

theorem angular_energy {height : ℝ → ℝ} (smooth : ContDiff ℝ ∞ height)
    (seam : height =ᶠ[𝓝 0] 0) (wall : height (π / 6) = 0) :
    0 ≤ ∫ z in (0 : ℝ)..(π / 6), cos (3 * z) * (deriv height z ^ 2 - 18 * height z ^ 2) := by
  let flux := fun z : ℝ => 3 * cos (3*z)^2 / sin (3*z) * height z ^ 2
  let rate := fun z : ℝ => (-18 * cos (3*z) - 9 * cos (3*z)^3 / sin (3*z)^2) * height z ^ 2 +
    (3 * cos (3*z)^2 / sin (3*z)) * (2 * height z * deriv height z)
  have positive (z : ℝ) (hz : 0 < z) (hz' : z ≤ π / 6) : 0 < sin (3 * z) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have fluxSeam : flux =ᶠ[𝓝 0] 0 := by
    filter_upwards [seam] with z eqn
    simp [flux, show height z = 0 from eqn]
  have fc : ContinuousOn flux (Icc 0 (π/6)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z; exact (continuousAt_const.congr_of_eventuallyEq fluxSeam).continuousWithinAt
    · have hs := (positive z (lt_of_le_of_ne hz.1 (Ne.symm hz0)) hz.2).ne'
      exact (((continuous_const.mul ((continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).continuousAt.div
        (continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hs).mul
        (smooth.continuous.pow 2).continuousAt).continuousWithinAt
  have fd (z : ℝ) (hz : z ∈ Ioo 0 (π/6)) : HasDerivAt flux (rate z) z := by
    have hs := (positive z hz.1 hz.2.le).ne'
    have id3 := (hasDerivAt_id z).const_mul (3 : ℝ)
    have dh := (smooth.differentiable (by simp) z).hasDerivAt
    convert ((((id3.cos.pow 2).const_mul 3).div id3.sin hs).mul (dh.pow 2)) using 1
    · rfl
    dsimp [rate]; field_simp; ring
  have energyCont : Continuous fun z => cos (3*z) * (deriv height z ^ 2 - 18 * height z ^ 2) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (((smooth.continuous_deriv (by simp)).pow 2).sub (continuous_const.mul (smooth.continuous.pow 2)))
  have integral := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (show 0 ≤ π / 6 by positivity) fc (fun z hz => (fd z hz).hasDerivWithinAt) energyCont.integrableOn_Icc
    (fun z hz => show rate z ≤ cos (3*z) * (deriv height z ^ 2 - 18 * height z ^ 2) by
      have hs := (positive z hz.1 hz.2.le).ne'
      have hr := rho_nonneg (Ioo_subset_Icc_self hz)
      apply sub_nonneg.mp
      convert mul_nonneg hr (sq_nonneg (deriv height z - 3 * cos (3*z) / sin (3*z) * height z)) using 1
      dsimp [rate]; field_simp; ring)
  simpa [flux, wall] using integral

end Cartan.CylinderAngularGroundState
