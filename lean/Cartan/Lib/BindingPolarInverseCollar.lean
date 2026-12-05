import Cartan.Lib.BindingPolarMetricModel

noncomputable section

open Set Matrix Filter Metric
open scoped Topology

namespace Cartan.BindingPolarInverseCollar

open FoldedBindingCollar BindingPolarMetricModel

theorem limit_inverse {param sectionMap} (polar : PolarFrame param sectionMap) {label height : ℝ}
    (labelMem : label ∈ Icc 0 (Real.pi / 6)) (heightMem : |height| ≤ 1 / 2 ^ 22) :
    (gram polar (0, label, height)).det ≠ 0 ∧
      ∀ row col, |(gram polar (0, label, height))⁻¹ row col| < 5 := by
  have ha : |height| ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have lower := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg height)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) ha
  rw [Real.cos_abs, Real.cos_pi_div_three] at lower
  have pos : 0 < Real.cos height := by linarith
  have lowerSq : 1 / 4 ≤ Real.cos height ^ 2 := by nlinarith [sq_nonneg (Real.cos height - 1 / 2)]
  rw [gram_zero polar labelMem height]
  constructor
  · simp [Matrix.det_diagonal, Fin.prod_univ_succ, pos.ne']
  · have invEq : (diagonal ![1, Real.cos height ^ 2, 1] : SqMat 3)⁻¹ =
        diagonal ![1, (Real.cos height ^ 2)⁻¹, 1] := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext row col
      fin_cases row <;> fin_cases col <;> simp [Matrix.diagonal, Matrix.one_apply, pos.ne']
    rw [invEq]
    have hi : (Real.cos height ^ 2)⁻¹ < 5 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    intro row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.diagonal, abs_of_pos pos, hi] <;> norm_num

theorem inverse_collar {param sectionMap} (polar : PolarFrame param sectionMap) :
    ∃ width > (0 : ℝ), ∀ radial label height : ℝ,
      0 ≤ radial → radial < width → label ∈ Icc 0 (Real.pi / 6) → |height| ≤ 1 / 2 ^ 22 →
      IsUnit (gram polar (radial, label, height)).det ∧
        ∀ row col, |(gram polar (radial, label, height))⁻¹ row col| ≤ 5 := by
  let base : Set (ℝ × ℝ) := Icc 0 (Real.pi / 6) ×ˢ Icc (-(1 / 2 ^ 22)) (1 / 2 ^ 22)
  have compact : IsCompact base := isCompact_Icc.prod isCompact_Icc
  let good (site : Site) : Prop := IsUnit (gram polar site).det ∧
    ∀ row col, |(gram polar site)⁻¹ row col| ≤ 5
  have near (pair : ℝ × ℝ) (mem : pair ∈ base) : ∀ᶠ site in 𝓝 ((0 : ℝ), pair), good site := by
    obtain ⟨det, bounds⟩ := limit_inverse polar mem.1 (abs_le.mpr mem.2)
    have gc := gram_continuous polar (site := (0, pair)) ⟨le_rfl, polar.positive.le⟩ mem.1
    have dc : ContinuousAt (fun site => (gram polar site).det) (0, pair) :=
      continuous_id.matrix_det.continuousAt.comp gc
    have ic : ContinuousAt (fun site => (gram polar site)⁻¹) (0, pair) :=
      (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ det)).comp gc
    have boundNear (row col : Fin 3) : ∀ᶠ site in 𝓝 ((0 : ℝ), pair), |(gram polar site)⁻¹ row col| ≤ 5 :=
      (((continuousAt_pi.mp (continuousAt_pi.mp ic row) col).abs).eventually_lt
        continuousAt_const (bounds row col)).mono fun _ h => h.le
    filter_upwards [dc.eventually_ne det, eventually_all.mpr (fun row => eventually_all.mpr (boundNear row))]
      with site nonzero bound using ⟨isUnit_iff_ne_zero.mpr nonzero, bound⟩
  have uniform := compact.eventually_forall_of_forall_eventually
    (P := fun radial pair => good (radial, pair)) near
  obtain ⟨width, positive, collar⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨width, positive, ?_⟩
  intro radial label height nonneg small labelMem heightMem
  apply collar (show radial ∈ ball 0 width by simpa [Real.dist_eq, abs_of_nonneg nonneg] using small)
    (label, height)
  exact ⟨labelMem, abs_le.mp heightMem⟩

end Cartan.BindingPolarInverseCollar
