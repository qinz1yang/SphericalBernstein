import Cartan.Lib.ClampedSplineExtension
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.ClampedBindingRowFactors

open SplineKnotContribution

private abbrev knots := clampedKnot 512

private theorem branch_past (degree index : ℕ) (past : 13 < index) (value : ℝ) :
    branch knots 13 degree index value = 0 := by
  induction degree generalizing index with
  | zero => simp [branch, past.ne']
  | succ degree ih => simp only [branch, ih index past, ih (index + 1) (by omega), mul_zero, add_zero]

theorem first_branch_factor (degree index power : ℕ) (bound : power + 13 ≤ index + degree) :
    ∃ factor : ℝ → ℝ, ContDiff ℝ ∞ factor ∧ ∀ value,
      branch knots 13 degree index value = value ^ power * factor value := by
  induction degree generalizing index power with
  | zero =>
    by_cases atEnd : index = 13
    · subst index
      have hz : power = 0 := by omega
      exact ⟨fun _ => 1, contDiff_const, by simp [branch, hz]⟩
    · exact ⟨fun _ => 0, contDiff_const, by simp [branch, atEnd]⟩
  | succ degree ih =>
    cases power with
    | zero => exact ⟨_, branch_smooth knots 13 (degree + 1) index, by simp⟩
    | succ power =>
      by_cases past : 13 < index
      · exact ⟨fun _ => 0, contDiff_const, by simp [branch_past _ _ past]⟩
      have knotZero : knots index = 0 := by simp [knots, clampedKnot, show index - 13 = 0 by omega]
      obtain ⟨left, leftSmooth, leftEq⟩ := ih index power (by omega)
      obtain ⟨right, rightSmooth, rightEq⟩ := ih (index + 1) (power + 1) (by omega)
      refine ⟨fun value => left value / knots (index + degree + 1) +
        (knots (index + degree + 2) - value) /
          (knots (index + degree + 2) - knots (index + 1)) * right value, by fun_prop, ?_⟩
      intro value
      rw [branch, leftEq, rightEq, knotZero, sub_zero, sub_zero, pow_succ]
      ring

theorem first_knot_bounds : 0 < knots 14 ∧ knots 14 ≤ 1 := by
  have caps := ClampedKnotGeometry.caps (index := 14) (by decide) (by decide)
  exact ⟨by linarith [caps.1], (ClampedKnotGeometry.monotone (show 14 ≤ 525 by decide)).trans
    (ClampedKnotGeometry.last (index := 525) (by decide)).le⟩

theorem basis_first_branch (index : Fin 525) {value : ℝ} (lower : 0 ≤ value) (upper : value < knots 14) :
    basisSpline (spans := 512) index value = branch knots 13 13 index.val value := by
  rw [basisSpline, ite_eq_right (upper.trans_le first_knot_bounds.2).ne]
  exact ClampedSplineExtension.piece_on_cell (ClampedKnotGeometry.first.trans_le lower) upper _ _

theorem fitted_first_factor (data : MovingData) (param : ℝ) (band : Fin 96) :
    ∃ factor : ℝ → ℝ, ContDiff ℝ ∞ factor ∧ ∀ value ∈ Ico 0 (knots 14),
      Folded.fittedRows data param band value = value ^ (3 * band.val) * factor value := by
  classical
  let control := fun index : Fin 525 => (fitControl data.profile band index param).re
  have factors (index : Fin 525) : ∃ coeff : ℝ → ℝ, ContDiff ℝ ∞ coeff ∧ ∀ value,
      branch knots 13 13 index.val value * control index = value ^ (3 * band.val) * coeff value := by
    by_cases past : 13 < index.val
    · exact ⟨fun _ => 0, contDiff_const, by simp [branch_past _ _ past]⟩
    by_cases masked : index.val < min (3 * band.val) 14
    · exact ⟨fun _ => 0, contDiff_const, by simp only [control, fitControl, ite_eq_left masked,
        Complex.zero_re, mul_zero, implies_true]⟩
    obtain ⟨factor, smooth, eqn⟩ := first_branch_factor 13 index.val (3 * band.val) (by omega)
    exact ⟨fun value => factor value * control index, smooth.mul contDiff_const,
      fun value => by rw [eqn, mul_assoc]⟩
  choose coeff smooth eqn using factors
  refine ⟨fun value => ∑ index, coeff index value, by fun_prop, ?_⟩
  intro value hv
  unfold Folded.fittedRows
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun index _ => by rw [basis_first_branch _ hv.1 hv.2]; exact eqn index value

end Cartan.ClampedBindingRowFactors
