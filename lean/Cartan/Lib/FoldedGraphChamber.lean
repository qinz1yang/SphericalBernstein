import Cartan.Lib.FoldedGraphDiagonal
import Cartan.Lib.PolarDiagonalRecovery
import Cartan.Lib.PolarOrderedDiagonalization
import Cartan.Lib.PolarSectionReordering

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphChamber

open FoldedGraphDiagonal Polar

private theorem angle_of_order (horizontal vertical : ℝ)
    (unit : horizontal ^ 2 + vertical ^ 2 = 1)
    (high : -2 * (vertical / √6) ≤ vertical / √6 + horizontal / √2)
    (low : vertical / √6 - horizontal / √2 ≤ -2 * (vertical / √6)) :
    ∃ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
      horizontal = Real.cos label ∧ vertical = Real.sin label := by
  have hpos : 0 ≤ horizontal := by
    have hh : 0 ≤ horizontal / √2 := by linarith only [high, low]
    by_contra! negative
    exact (not_lt_of_ge hh) (div_neg_of_neg_of_pos negative (by positivity))
  have hs : (horizontal / √2) ^ 2 = horizontal ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have vs : (vertical / √6) ^ 2 = vertical ^ 2 / 6 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have product := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr low)
  have hb : vertical ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [product, hs, vs, unit]
  have bounds := abs_le.mp ((sq_le_sq₀ (abs_nonneg vertical) (by norm_num : (0 : ℝ) ≤ 1/2)).mp
    (by simpa only [sq_abs] using hb))
  have half : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  refine ⟨Real.arcsin vertical, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [Real.arcsin_neg, half] using Real.arcsin_le_arcsin bounds.1
  · simpa only [half] using Real.arcsin_le_arcsin bounds.2
  · rw [Real.cos_arcsin, show 1 - vertical ^ 2 = horizontal ^ 2 by linarith, Real.sqrt_sq hpos]
  · exact (Real.sin_arcsin (by linarith [bounds.1]) (by linarith [bounds.2])).symm

theorem unit_presentation (matrix : traceFree) (unit : ‖matrix‖ = 1) :
    ∃ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
      ∃ rotation : Rotation, matrix = conjugate rotation (circle label) := by
  obtain ⟨values, rotation, ordered, sumZero, diagEq⟩ := exists_ordered_rotation matrix
  let swap := Equiv.swap (1 : Fin 3) 2
  obtain ⟨twist, permutes⟩ := exists_rotation_permuting_diagonal swap
  let coord := coordOfValues (values ∘ swap) 0 0
  have spectral : eigenvalues coord = values ∘ swap :=
    eigenvalues_coordOfValues ((Equiv.sum_comp swap values).trans sumZero) 0 0
  have turned : conjugate (twist * rotation) matrix = plane (coord 0) (coord 1) := by
    rw [rotate_mul]
    apply Subtype.ext
    change twist.val * (conjugate rotation matrix).val * twist.valᵀ = _
    rw [diagEq, permutes, ← spectral]
    exact (section_frame_diagonal coord).symm
  have hnorm : ‖plane (coord 0) (coord 1)‖ = 1 := by
    rw [← turned, norm_polar_conjugate, unit]
  have hunit := plane_norm_sq (coord 0) (coord 1)
  rw [hnorm, one_pow] at hunit
  have high : eigenvalues coord 2 ≤ eigenvalues coord 0 := by
    rw [spectral]
    simpa [swap, Equiv.swap_apply_def] using ordered (show (0 : Fin 3) ≤ 1 by decide)
  have low : eigenvalues coord 1 ≤ eigenvalues coord 2 := by
    rw [spectral]
    simpa [swap, Equiv.swap_apply_def] using ordered (show (1 : Fin 3) ≤ 2 by decide)
  obtain ⟨label, member, hx, hy⟩ := angle_of_order (coord 0) (coord 1) hunit.symm high low
  rw [hx, hy] at turned
  refine ⟨label, member, (twist * rotation)⁻¹, ?_⟩
  change matrix = conjugate _ (plane _ _)
  rw [← turned, ← rotate_mul, inv_mul_cancel, rotate_one]

end Cartan.FoldedGraphChamber
