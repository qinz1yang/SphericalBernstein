import Cartan.Spec.bounded_jet_ball_gradient_holder
import Cartan.Lib.CompensatedFluxHolder

noncomputable section

open Metric Set
open scoped ContDiff

namespace Cartan.Proof

open DivergenceJets

theorem bounded_jet_ball_gradient_holder : Cartan.Spec.bounded_jet_ball_gradient_holder := by
  intro dim dimension heightBound slopeBound lower cap heightNonneg slopeNonneg lowerPos capNonneg
  have scaleNonneg : 0 ≤ 2 / lower := by positivity
  have capBound := mul_nonneg scaleNonneg capNonneg
  have forceBound := mul_nonneg scaleNonneg (add_nonneg capNonneg
    (mul_nonneg capNonneg (zero_le_one.trans (le_max_left 1 slopeBound))))
  obtain ⟨exponent, constant, expPos, expLt, constNonneg, holder⟩ :=
    CompensatedFluxHolder.interior_estimate dimension (radius := 2) (by norm_num) slopeNonneg capBound forceBound
  let bound := max constant (max heightBound slopeBound)
  have big : constant ≤ bound := le_max_left ..
  refine ⟨exponent, bound, expPos, expLt.le, constNonneg.trans big, ?_⟩
  intro flux source graph box reg trace equation
  have fit : ball (0 : Space dim) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  refine ⟨(reg.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).mono fit, ?_, ?_⟩
  · intro order orderBound pos member
    obtain rfl | rfl : order = 0 ∨ order = 1 := by omega
    · rw [norm_iteratedFDeriv_zero]
      exact (trace pos (fit member)).1.trans ((le_max_left ..).trans (le_max_right ..))
    · rw [norm_iteratedFDeriv_one, norm_fderiv_eq_norm_gradient]
      exact (trace pos (fit member)).2.trans ((le_max_right ..).trans (le_max_right ..))
  · intro left leftMem right rightMem
    have powerNonneg := Real.rpow_nonneg (norm_nonneg (left - right)) exponent
    have linearBound : ‖fderiv ℝ graph left - fderiv ℝ graph right‖ ≤ constant * ‖left - right‖ ^ exponent := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg constNonneg powerNonneg)
      intro direction unit
      have data := JetBoxDirectionalData.directional_data lowerPos box reg trace equation direction unit.le
      simpa [directionalSlope] using holder 0 _ _ _ _ _ data left (by simpa using leftMem) right (by simpa using rightMem)
    apply (ContinuousMultilinearMap.opNorm_le_iff (mul_nonneg (constNonneg.trans big) powerNonneg)).2
    intro args
    simpa using ((fderiv ℝ graph left - fderiv ℝ graph right).le_opNorm (args 0)).trans
      (mul_le_mul_of_nonneg_right (linearBound.trans (mul_le_mul_of_nonneg_right big powerNonneg)) (norm_nonneg _))

end Cartan.Proof
