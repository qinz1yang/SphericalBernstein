import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.PhysicalPrincipalCongruence
import Cartan.Lib.PhysicalParallelGramLaw
import Cartan.Lib.RoundCodimensionTwoFrame
import Cartan.Lib.AngularFrameArea

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.PhysicalPrincipalRayGram

open Angular PhysicalSectionRayDifferential PhysicalPrincipalCongruence PhysicalParallelGramLaw
open PhysicalDistanceMassForms

variable {point normal : Vec 4} {velocity normalRate : Fin 2 → Vec 4} {form : SqMat 2}

private theorem reframe_perp {vectors : Fin 2 → Vec 4} {vec : Vec 4}
    (perp : ∀ index, ⟪vectors index, vec⟫_ℝ = 0) (basis : SqMat 2) (index : Fin 2) :
    ⟪reframe vectors basis index, vec⟫_ℝ = 0 := by
  simp [reframe, synth, inner_add_left, real_inner_smul_left, perp]

theorem principal_normal_rate (frame : RayFrame point normal velocity normalRate form)
    (chart : Chart (gram ℝ velocity) form) (index : Fin 2) :
    reframe normalRate chart.basis index = -chart.curv index • reframe velocity chart.basis index := by
  let tangents := reframe velocity chart.basis
  let rates := reframe normalRate chart.basis
  have orth : Orthonormal ℝ tangents := Matrix.gram_eq_one_iff_orthonormal.mp
    ((gram_reframe velocity chart.basis).trans chart.metric_eq)
  have mixed (first second : Fin 2) : ⟪rates first, tangents second⟫_ℝ = -(diagonal chart.curv first second) := by
    rw [← chart.form_eq]
    simp only [rates, tangents, reframe, synth, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, frame.rate_velocity, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.col_apply, Fin.sum_univ_two]
    ring
  let residual := rates index + chart.curv index • tangents index
  have residual_perp (other : Fin 2) : ⟪tangents other, residual⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp only [residual, inner_add_left, real_inner_smul_left, mixed, orthonormal_iff_ite.mp orth,
      Matrix.diagonal_apply]
    split_ifs with equal
    · simp [equal]
    · simp
  have perp_point := reframe_perp frame.vel_point chart.basis
  have perp_normal := reframe_perp frame.vel_normal chart.basis
  have res_point : ⟪point, residual⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp [residual, rates, tangents, inner_add_left, real_inner_smul_left, perp_point,
      reframe_perp frame.rate_point]
  have res_normal : ⟪residual, normal⟫_ℝ = 0 := by
    simp [residual, rates, tangents, inner_add_left, real_inner_smul_left, perp_normal,
      reframe_perp frame.rate_normal]
  have nz {vec : Vec 4} (unit : ‖vec‖ = 1) : vec ≠ 0 := norm_ne_zero_iff.mp (unit ▸ one_ne_zero)
  obtain ⟨scalar, eqn⟩ := Round.normal_multiple_of_frame (by decide : Fintype.card (Fin 2) + 2 = 4) orth
    (nz frame.point_unit) (nz frame.normal_unit) perp_point perp_normal residual_perp frame.perpendicular res_point
  rw [← eqn, real_inner_smul_left, real_inner_self_eq_norm_sq, frame.normal_unit] at res_normal
  have zero : scalar = 0 := by simpa using res_normal
  have eq_zero : rates index + chart.curv index • tangents index = 0 := by
    change residual = 0
    rw [← eqn, zero, zero_smul]
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left eq_zero

theorem displaced_metric (frame : RayFrame point normal velocity normalRate form)
    (chart : Chart (gram ℝ velocity) form) (height : ℝ) (slope : Coords 2) (displaced : Fin 2 → Vec 4)
    (rate : ∀ index, displaced index = Real.cos height • velocity index + Real.sin height • normalRate index +
      slope index • Round.normalDirection point normal height) :
    chart.basisᵀ * gram ℝ displaced * chart.basis =
      tiltedMetric (parallelFactor chart.curv height) (chart.basisᵀ *ᵥ slope) := by
  let ray := Round.normalDirection point normal height
  let tangents := reframe velocity chart.basis
  have orth : Orthonormal ℝ tangents := Matrix.gram_eq_one_iff_orthonormal.mp
    ((gram_reframe velocity chart.basis).trans chart.metric_eq)
  have normal_point : ⟪normal, point⟫_ℝ = 0 := (real_inner_comm _ _).trans frame.perpendicular
  have unit : ⟪ray, ray⟫_ℝ = 1 := by
    simp only [ray, Round.normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, normal_point, frame.perpendicular]
    simp only [real_inner_self_eq_norm_sq, frame.point_unit, frame.normal_unit]
    nlinarith only [Real.sin_sq_add_cos_sq height]
  have ray_perp (index : Fin 2) : ⟪tangents index, ray⟫_ℝ = 0 := by
    simp [tangents, ray, Round.normalDirection, inner_add_right, real_inner_smul_right,
      reframe_perp frame.vel_point, reframe_perp frame.vel_normal]
  have reframe_eq (index : Fin 2) : reframe displaced chart.basis index =
      parallelFactor chart.curv height index • tangents index + (chart.basisᵀ *ᵥ slope) index • ray := by
    calc
      _ = Real.cos height • tangents index + Real.sin height • reframe normalRate chart.basis index +
          (chart.basisᵀ *ᵥ slope) index • ray := by
        simp only [reframe, synth, tangents, rate, ← show Round.normalDirection point normal height = ray from rfl,
          Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply,
          smul_add, add_smul, smul_smul]
        simp only [mul_comm]
        abel
      _ = _ := by
        rw [principal_normal_rate frame chart]
        simp [parallelFactor, smul_smul, tangents, mul_comm, sub_eq_add_neg, add_smul]
  rw [← gram_reframe]
  ext first second
  change ⟪reframe displaced chart.basis first, reframe displaced chart.basis second⟫_ℝ = _
  simp only [reframe_eq, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ray_perp, fun index => (real_inner_comm (tangents index) ray).trans (ray_perp index), unit,
    orthonormal_iff_ite.mp orth, tiltedMetric, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  split_ifs with equal
  · subst second
    ring
  · ring

theorem graph_laws {metric form displaced : SqMat 2} (chart : Chart metric form) {height : ℝ} {slope : Coords 2}
    (pos : ∀ index, 0 < parallelFactor chart.curv height index)
    (eqn : chart.basisᵀ * displaced * chart.basis = tiltedMetric (parallelFactor chart.curv height) (chart.basisᵀ *ᵥ slope)) :
    let square := slopeSquare (parallelFactor chart.curv height) (chart.basisᵀ *ᵥ slope)
    Real.sqrt displaced.det = Real.sqrt metric.det * (∏ index, parallelFactor chart.curv height index) * Real.sqrt (1 + square) ∧
      quadratic displaced⁻¹ slope = square / (1 + square) := by
  let factors := parallelFactor chart.curv height
  let square := slopeSquare factors (chart.basisᵀ *ᵥ slope)
  obtain ⟨det_eq, inv_eq⟩ := tilted_laws factors (chart.basisᵀ *ᵥ slope) pos
  have center_det := congrArg Matrix.det chart.metric_eq
  have graph_det := congrArg Matrix.det eqn
  simp only [det_mul, det_transpose, det_one] at center_det graph_det
  have combined : displaced.det = metric.det * ((∏ index, factors index) ^ 2 * (1 + square)) := by
    rw [← det_eq, ← graph_det]
    linear_combination -displaced.det * center_det
  have metric_pos : 0 ≤ metric.det := by
    by_contra! neg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg chart.basis.det) neg.le
    nlinarith only [this, center_det]
  refine ⟨?_, ?_⟩
  · rw [combined, Real.sqrt_mul metric_pos, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Finset.prod_nonneg fun index _ => (pos index).le), ← mul_assoc]
  · rw [← congruence_dual (metric := displaced) chart.unit, eqn]
    exact inv_eq

end Cartan.PhysicalPrincipalRayGram
