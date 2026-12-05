import Cartan.Proof.spectral_common_projection_of_shifted_counts
import Cartan.Proof.spectral_gap_inverse_and_projection_stability

noncomputable section

open Set MeasureTheory

namespace Cartan.SharpPrescribedEnergy

abbrev gap : ℝ := 255 / 65536
abbrev areaBudget : ℝ := 791 / 2 ^ 23 + 351 / 120000
abbrev volumeBudget : ℝ := 1 / 65536

theorem integrated_change_le {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {change : ℝ → Space} (bound : ∀ scale ∈ Icc (0 : ℝ) 1,
      ‖change scale‖ ≤ scale * areaBudget + volumeBudget) :
    ‖∫ scale in (0 : ℝ)..1, change scale‖ ≤ areaBudget / 2 + volumeBudget := by
  have cont : Continuous (fun scale : ℝ => scale * areaBudget + volumeBudget) := by fun_prop
  calc
    _ ≤ ∫ scale in (0 : ℝ)..1, scale * areaBudget + volumeBudget := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (cont.intervalIntegrable ..)
      exact Filter.Eventually.of_forall fun scale member => bound scale ⟨member.1.le, member.2⟩
    _ = _ := by
      have linear : Continuous (fun scale : ℝ => scale * areaBudget) := by fun_prop
      rw [intervalIntegral.integral_add (linear.intervalIntegrable ..) intervalIntegrable_const, intervalIntegral.integral_mul_const]
      norm_num [integral_id, gap, areaBudget, volumeBudget]

theorem norm_sq_le_of_forced_equation {Energy : Type} [NormedAddCommGroup Energy]
    [InnerProductSpace ℝ Energy] [CompleteSpace Energy] {original perturbed : Energy →L[ℝ] Energy}
    (symmetric : IsSelfAdjoint original) (symmetricPerturbed : IsSelfAdjoint perturbed)
    (bracket : Spectral.BracketsIndex 2 (Spectral.shiftedValue original gap)
      (Spectral.shiftedValue original (-gap))) (small : ‖perturbed - original‖ ≤ areaBudget / 2 + volumeBudget)
    {height rhs : Energy} {time : ℝ} (interval : time ∈ Icc (0 : ℝ) 1)
    (forcing : ‖rhs‖ ≤ 1 / 2 ^ 52) (equation : perturbed height = (-time) • rhs) :
    ‖height‖ ^ 2 ≤ (94 / (10 : ℝ) ^ 15) ^ 2 := by
  have separated := (Proof.spectral_common_projection_of_shifted_counts Energy original (-gap) gap 2
    symmetric (by norm_num) bracket).1.mono_right Ioo_subset_Ico_self
  have strict : ‖perturbed - original‖ < gap := small.trans_lt (by norm_num [areaBudget, volumeBudget, gap])
  obtain ⟨inverse, leftInv, _, normInv⟩ := (Proof.spectral_gap_inverse_and_projection_stability
    Energy original perturbed gap symmetric symmetricPerturbed (by norm_num) separated strict).2.1
  have restored : inverse (perturbed height) = height := by
    change (inverse * perturbed) height = height
    rw [leftInv]; rfl
  have loadBound : ‖perturbed height‖ ≤ 1 / 2 ^ 52 := by
    rw [equation, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg interval.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) interval.2).trans forcing
  have invBound : ‖inverse‖ ≤ 1 / (gap - (areaBudget / 2 + volumeBudget)) :=
    normInv.trans (one_div_le_one_div_of_le (by norm_num [gap, areaBudget, volumeBudget]) (sub_le_sub_left small gap))
  have finalBound : ‖height‖ ≤ 94 / (10 : ℝ) ^ 15 := by
    calc ‖height‖ = ‖inverse (perturbed height)‖ := congrArg norm restored.symm
         _ ≤ ‖inverse‖ * ‖perturbed height‖ := inverse.le_opNorm _
         _ ≤ _ := mul_le_mul invBound loadBound (norm_nonneg _) (by norm_num [gap, areaBudget, volumeBudget])
         _ ≤ 94 / (10 : ℝ) ^ 15 := by norm_num [gap, areaBudget, volumeBudget]
  exact pow_le_pow_left₀ (norm_nonneg _) finalBound 2

end Cartan.SharpPrescribedEnergy
