import Cartan.Spec.folded_axial_prepared_barrier_drop
import Cartan.Spec.folded_axial_trial_tail_agreement
import Cartan.Spec.folded_axial_window_four_jet_stability
import Cartan.Spec.folded_axial_undivided_euler_stability
import Cartan.Spec.folded_axial_euler_wall_vanishing
import Cartan.Spec.folded_axial_pinned_quotient_transfer

namespace Cartan.Glue

open Folded SharpContinuation FoldedAxialBarrierContact FoldedAxialTraceWindow

theorem folded_axial_prepared_barrier_drop :
    Spec.folded_axial_trial_tail_agreement → Spec.folded_axial_window_four_jet_stability →
    Spec.folded_axial_undivided_euler_stability → Spec.folded_axial_euler_wall_vanishing →
    Spec.folded_axial_pinned_quotient_transfer → Spec.folded_axial_prepared_barrier_drop := by
  intro tail jets euler wall transfer moving dim large param tube cyl
  have dimBound : (8 : ℝ) ≤ dim := by exact_mod_cast large
  have positive : 0 < parameter dim := div_pos (by norm_num) (by linarith)
  obtain ⟨left, leftLt, exactTail⟩ := tail moving dim large tube
  obtain ⟨bound, boundNonneg, stable⟩ := euler moving _ positive tube cyl left leftLt
  obtain ⟨error, errorPos, compare⟩ := transfer moving _ positive tube left leftLt bound boundNonneg
  obtain ⟨tolerance, tolerancePos, evaluate⟩ := stable error errorPos
  obtain ⟨cutoff, cutoffPos, atCutoff⟩ := exactTail.and (jets moving dim large tube left leftLt tolerance tolerancePos)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready trace logq label regularSite amp ampBound
  obtain ⟨onTail, onWindow⟩ := atCutoff rows force ready
  let actual := sectionSlice (roundSection moving rows)
  let reference := angularSlice moving (parameter dim)
  let updated := increment actual (parameter dim) logq label amp
  let fitted := increment reference (parameter dim) logq label amp
  have incrementError : |updated - fitted| ≤ |amp| / 4 := by
    by_cases below : logq < left
    · have same : updated = fitted := onTail logq label below regularSite amp
      rw [same, sub_self, abs_zero]
      positivity
    · have inWindow : logq ∈ times left :=
        ⟨le_of_not_gt below, (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3 / 8)).2 regularSite.1⟩
      obtain ⟨referenceWall, actualWall⟩ := wall moving (parameter dim) rows
      exact compare actual referenceWall actualWall (evaluate actual onWindow) logq inWindow label regularSite amp ampBound
  have fittedDrop : amp * fitted ≤ -(amp ^ 2) := by
    have sameTrial : trial amp = fun time _ => amp * (1 - 4 * Real.exp (2 * time)) := by
      funext time angle
      simp only [trial, profile, two_mul, Real.exp_add, pow_two]
    change amp * (contactTrace reference _ (trial amp) logq label - contactTrace reference _ 0 logq label) ≤ _
    rw [sameTrial]
    exact (cyl.ends logq label amp regularSite.2 ampBound).1 regularSite.1
  have signedError : amp * (updated - fitted) ≤ amp ^ 2 / 4 := calc
    amp * (updated - fitted) ≤ |amp * (updated - fitted)| := le_abs_self _
    _ = |amp| * |updated - fitted| := abs_mul ..
    _ ≤ |amp| * (|amp| / 4) := mul_le_mul_of_nonneg_left incrementError (abs_nonneg amp)
    _ = amp ^ 2 / 4 := by rw [← mul_div_assoc, ← sq, sq_abs]
  change amp * updated ≤ -(3 / 4) * amp ^ 2
  linarith only [fittedDrop, signedError]

end Cartan.Glue
