import Cartan.Lib.FoldedGraphDiagonal

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphSpectrum

open FoldedGraphDiagonal

private theorem plane_det (horizontal vertical : ℝ) :
    3 * √6 * (plane horizontal vertical).val.det =
      3 * horizontal ^ 2 * vertical - vertical ^ 3 := by
  change 3 * √6 * (frameMatrix _).det = _
  simp [Matrix.det_fin_three, frameMatrix]
  have fourth : Real.sqrt 6 ^ 4 = 36 := by
    calc
      Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
      _ = 36 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  ring_nf <;> norm_num [fourth] <;> ring

theorem circle_det (label : ℝ) :
    3 * √6 * (circle label).val.det = Real.sin (3 * label) := by
  rw [circle, plane_det, Real.sin_three_mul]
  linear_combination 3 * Real.sin label * Real.sin_sq_add_cos_sq label

private theorem det_rotate (rotation : Rotation) (matrix : traceFree) :
    (conjugate rotation matrix).val.det = matrix.val.det := by
  change (rotation.val * matrix.val * rotation.valᵀ).det = _
  simp only [det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.mp rotation.property).2,
    one_mul, mul_one]

theorem label_unique {first second : ℝ} (hf : first ∈ Icc (-(Real.pi / 6)) (Real.pi / 6))
    (hs : second ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) (outer inner : Rotation)
    (agree : conjugate outer (circle first) = conjugate inner (circle second)) : first = second := by
  have detEq := congrArg (fun mat : traceFree => mat.val.det) agree
  simp only [det_rotate] at detEq
  have sineEq : Real.sin (3 * first) = Real.sin (3 * second) := by
    rw [← circle_det, ← circle_det, detEq]
  have angleEq := Real.strictMonoOn_sin.injOn
    (show 3 * first ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hf.1], by linarith [hf.2]⟩)
    (show 3 * second ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩) sineEq
  linarith

private theorem plane_gaps (horizontal vertical : ℝ) :
    let mat := (plane horizontal vertical).val
    √2 * (mat 0 0 - mat 1 1) * (mat 0 0 - mat 2 2) * (mat 2 2 - mat 1 1) =
      horizontal * (horizontal ^ 2 - 3 * vertical ^ 2) := by
  change √2 * ((frameMatrix _) 0 0 - (frameMatrix _) 1 1) * _ * _ = _
  dsimp [plane, frame, frameMatrix]
  ring_nf <;> norm_num <;> ring_nf <;> norm_num <;> ring

theorem simple_circle {label : ℝ} (regular : Real.cos (3 * label) ≠ 0) :
    Function.Injective (fun index : Fin 3 => (circle label).val index index) := by
  have formula := plane_gaps (Real.cos label) (Real.sin label)
  change √2 * (_ - _) * (_ - _) * (_ - _) = _ at formula
  have cosine : Real.cos label * (Real.cos label ^ 2 - 3 * Real.sin label ^ 2) =
      Real.cos (3 * label) := by
    rw [Real.cos_three_mul]
    linear_combination -3 * Real.cos label * Real.sin_sq_add_cos_sq label
  rw [cosine] at formula
  intro first second equal
  by_contra different
  apply regular
  rw [← formula]
  change (circle label).val first first = (circle label).val second second at equal
  change √2 * ((circle label).val 0 0 - (circle label).val 1 1) *
    ((circle label).val 0 0 - (circle label).val 2 2) *
    ((circle label).val 2 2 - (circle label).val 1 1) = 0
  simp only [mul_eq_zero, sub_eq_zero]
  fin_cases first <;> fin_cases second <;>
    first | exact (different rfl).elim | solve_by_elim [Or.inl, Or.inr, Eq.symm]

end Cartan.FoldedGraphSpectrum
