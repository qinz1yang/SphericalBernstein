import Cartan.Lib.BindingDiskAngularInversion

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingDiskRadialUniqueness

open BindingDiskAngularInversion

theorem gradient_bound {diskWidth bound : ℝ} {scalar : Vec 5 → ℝ}
    (disk : DiskBounds diskWidth bound scalar) (positive : 0 < diskWidth)
    {vec : Vec 5} (inside : vec ∈ ball 0 diskWidth) : ‖fderiv ℝ scalar vec‖ ≤ bound * ‖vec‖ := by
  have smooth (point : Vec 5) (member : point ∈ ball 0 diskWidth) : ContDiffAt ℝ ∞ scalar point :=
    disk.smooth.contDiffAt (isOpen_ball.mem_nhds member)
  have hess (point : Vec 5) (member : point ∈ ball 0 diskWidth) :
      ‖fderiv ℝ (fderiv ℝ scalar) point‖ ≤ bound := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact disk.hessian point member
  have estimate := (convex_ball (0 : Vec 5) diskWidth).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ scalar) (fun point member =>
      ((smooth point member).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)) hess
    (mem_ball_self positive) inside
  simpa only [disk.flat, sub_zero] using estimate

theorem radial_strictMono {diskWidth bound limit : ℝ} {scalar : Vec 5 → ℝ}
    (disk : DiskBounds diskWidth bound scalar) (positive : 0 < limit) (within : limit ≤ diskWidth)
    (boundPos : 0 ≤ bound) (small : bound * limit ≤ 1/2) {unitVec : Vec 5} (unit : ‖unitVec‖ = 1) :
    StrictMonoOn (fun length : ℝ => length ^ 2 + scalar (length • unitVec) ^ 2) (Ico 0 limit) := by
  have subset := ball_subset_ball (x := (0 : Vec 5)) within
  have lip (first second : Vec 5) (left : first ∈ ball 0 limit) (right : second ∈ ball 0 limit) :
      ‖scalar second - scalar first‖ ≤ (1/2 : ℝ) * ‖second-first‖ := by
    apply (convex_ball (0 : Vec 5) limit).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := scalar) _ _ left right
    · exact fun point member => (disk.smooth.contDiffAt (isOpen_ball.mem_nhds (subset member))).differentiableAt (by simp)
    · intro point member
      exact (gradient_bound disk (positive.trans_le within) (subset member)).trans
        ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp member).le boundPos).trans small)
  have along {first second : ℝ} (left : first ∈ Ico 0 limit) (right : second ∈ Ico 0 limit)
      (order : first ≤ second) : |scalar (second • unitVec) - scalar (first • unitVec)| ≤ (second-first)/2 := by
    have member {length : ℝ} (valid : length ∈ Ico 0 limit) : length • unitVec ∈ ball 0 limit := by
      simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg valid.1, unit] using valid.2
    have estimate := lip _ _ (member left) (member right)
    rw [← sub_smul, norm_smul, unit, mul_one] at estimate
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr order)] at estimate
    linarith
  intro first left second right order
  have base := along (first := 0) ⟨le_rfl, positive⟩ left left.1
  simp only [zero_smul, disk.origin, sub_zero] at base
  obtain ⟨negBound, posBound⟩ := abs_le.mp base
  obtain ⟨negDiff, posDiff⟩ := abs_le.mp (along left right order.le)
  have plus : first + scalar (first • unitVec) < second + scalar (second • unitVec) := by linarith
  have minus : first - scalar (first • unitVec) < second - scalar (second • unitVec) := by linarith
  have plusSq := (sq_lt_sq₀ (by linarith [left.1] : 0 ≤ first + scalar (first • unitVec))
    (by linarith [left.1] : 0 ≤ second + scalar (second • unitVec))).mpr plus
  have minusSq := (sq_lt_sq₀ (by linarith [left.1] : 0 ≤ first - scalar (first • unitVec))
    (by linarith [left.1] : 0 ≤ second - scalar (second • unitVec))).mpr minus
  dsimp only
  nlinarith only [plusSq, minusSq]

end Cartan.BindingDiskRadialUniqueness
