import Mathlib

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Cartan.ParametricWallGapDivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def divide (wall : ℝ) (field : E × ℝ → ℝ) (point : E × ℝ) :=
  if point.2 = wall then -fderiv ℝ field point (0, 1) else field point / (wall - point.2)

theorem divide_continuousAt {wall : ℝ} {field : E × ℝ → ℝ} {point : E × ℝ}
    (regular : ContDiffAt ℝ 1 field point) (zero : ∀ base, field (base, wall) = 0) :
    ContinuousAt (divide wall field) point := by
  rcases point with ⟨base, label⟩
  by_cases onWall : label = wall
  · subst label
    let rate := fun arg : E × ℝ => fderiv ℝ field arg (0, 1)
    have cont : ContinuousAt rate (base, wall) :=
      ((regular.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt
    apply Metric.continuousAt_iff.mpr
    intro error positive
    have near := (cont.eventually (ball_mem_nhds _ positive)).and (regular.eventually (by decide))
    obtain ⟨radius, pos, all⟩ := Metric.eventually_nhds_iff.mp near
    refine ⟨radius, pos, ?_⟩
    rintro ⟨other, angle⟩ bound
    have coord := max_lt_iff.mp (show max (dist other base) (dist angle wall) < radius from bound)
    have mean {lo hi : ℝ} (order : lo < hi)
        (within : ∀ arg ∈ Icc lo hi, dist arg wall < radius) :
        ∃ sample ∈ Ioo lo hi, rate (other, sample) =
          (field (other, hi) - field (other, lo)) / (hi - lo) := by
      have hd (arg : ℝ) (inside : arg ∈ Icc lo hi) :
          HasDerivAt (fun value => field (other, value)) (rate (other, arg)) arg :=
        ((all (y := (other,arg)) (max_lt coord.1 (within arg inside))).2.differentiableAt
          (by decide)).hasFDerivAt.comp_hasDerivAt arg ((hasDerivAt_const arg other).prodMk (hasDerivAt_id arg))
      obtain ⟨sample, inside, eqn⟩ := exists_deriv_eq_slope (fun value => field (other, value)) order
        (fun arg mem => (hd arg mem).continuousAt.continuousWithinAt)
        (fun arg mem => (hd arg (Ioo_subset_Icc_self mem)).differentiableAt.differentiableWithinAt)
      exact ⟨sample, inside, (hd sample (Ioo_subset_Icc_self inside)).deriv.symm.trans eqn⟩
    have boundRate (sample : ℝ) (small : dist sample wall < radius) :
        dist (-rate (other, sample)) (-rate (base, wall)) < error := by
      rw [dist_neg_neg]
      exact (all (y := (other, sample)) (max_lt coord.1 small)).1
    simp only [divide, if_pos rfl]
    rcases lt_trichotomy angle wall with left | same | right
    · have within : ∀ arg ∈ Icc angle wall, dist arg wall < radius := by
        intro arg mem
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr mem.2)]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr left.le)] at coord
        linarith [coord.2, mem.1]
      obtain ⟨sample, inside, eqn⟩ := mean left within
      rw [zero, zero_sub, neg_div] at eqn
      rw [if_neg left.ne, ← neg_neg (field (other, angle) / (wall - angle)), ← eqn]
      exact boundRate sample (within sample (Ioo_subset_Icc_self inside))
    · subst angle
      simpa [rate] using boundRate wall (by simpa using pos)
    · have within : ∀ arg ∈ Icc wall angle, dist arg wall < radius := by
        intro arg mem
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr mem.1)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr right.le)] at coord
        linarith [coord.2, mem.2]
      obtain ⟨sample, inside, eqn⟩ := mean right within
      rw [zero, sub_zero] at eqn
      rw [if_neg right.ne', ← neg_sub (a := angle) (b := wall), div_neg, ← eqn]
      exact boundRate sample (within sample (Ioo_subset_Icc_self inside))
  · apply (regular.continuousAt.div ((continuousAt_const (y := wall)).sub continuousAt_snd) (sub_ne_zero.mpr (Ne.symm onWall))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually_ne onWall] with arg outside
    simp [divide, outside]

end Cartan.ParametricWallGapDivision
