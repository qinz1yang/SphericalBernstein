import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.FoldedOrbitLift

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphPresentation

open FoldedGraphDiagonal FoldedOrbitLift Polar

structure Presentation (dim : ℕ) where
  beta : ℝ
  beta_mem : beta ∈ Icc (0 : ℝ) (Real.pi / 2)
  label : ℝ
  label_mem : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)
  axis : Vec dim
  axis_unit : ‖axis‖ = 1
  rotation : Rotation

def Presents {dim : ℕ} (rep : Presentation dim) (point : Sphere (dim + 4)) : Prop :=
  ((split dim 5) point.val).fst = Real.cos rep.beta • rep.axis ∧
    matrixPart point = conjugate rep.rotation (Real.sin rep.beta • circle rep.label)

set_option maxHeartbeats 1500000 in
theorem exists_source {dim : ℕ} (rep : Presentation dim) : ∃ point, Presents rep point := by
  let axial := Real.cos rep.beta • rep.axis
  let mat := conjugate rep.rotation (Real.sin rep.beta • circle rep.label)
  let vec := (split dim 5).symm (WithLp.toLp 2 (axial, frame.symm mat))
  have unit : ‖vec‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [show ‖vec‖ = _ from (split dim 5).symm.norm_map _, WithLp.prod_norm_sq_eq_of_L2]
    change ‖axial‖ ^ 2 + ‖frame.symm mat‖ ^ 2 = _
    rw [frame.symm.norm_map, norm_polar_conjugate]
    change ‖Real.cos rep.beta • rep.axis‖ ^ 2 + ‖Real.sin rep.beta • circle rep.label‖ ^ 2 = 1 ^ 2
    simp only [norm_smul, rep.axis_unit, circle_norm, Real.norm_eq_abs, mul_one, sq_abs, one_pow]
    linarith only [Real.sin_sq_add_cos_sq rep.beta]
  refine ⟨⟨vec, mem_sphere_zero_iff_norm.mpr unit⟩, ?_⟩
  have blocks := (split dim 5).apply_symm_apply (WithLp.toLp 2 (axial, frame.symm mat))
  change ((split dim 5) vec).fst = axial ∧ frame ((split dim 5) vec).snd = mat
  rw [show split dim 5 vec = _ from blocks]
  exact ⟨rfl, frame.apply_symm_apply _⟩

set_option maxHeartbeats 1500000 in
theorem exists_presentation {dim : ℕ} (positive : 0 < dim) (point : Sphere (dim + 4)) :
    ∃ rep : Presentation dim, Presents rep point := by
  let axial := ((split dim 5) point.val).fst
  let mat := matrixPart point
  have squared : ‖axial‖ ^ 2 + ‖mat‖ ^ 2 = 1 := by
    change _ + ‖frame _‖ ^ 2 = 1
    rw [frame.norm_map]
    have parts := WithLp.prod_norm_sq_eq_of_L2 ((split dim 5) point.val)
    rw [(split dim 5).norm_map, mem_sphere_zero_iff_norm.mp point.property, one_pow] at parts
    exact parts.symm
  let beta := Real.arcsin ‖mat‖
  have hb : beta ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arcsin_nonneg.mpr (norm_nonneg _), Real.arcsin_le_pi_div_two _⟩
  have sine : Real.sin beta = ‖mat‖ := Real.sin_arcsin (by linarith [norm_nonneg mat])
    (by nlinarith [sq_nonneg ‖axial‖, norm_nonneg mat])
  have cosine : Real.cos beta = ‖axial‖ := by
    change Real.cos (Real.arcsin _) = _
    rw [Real.cos_arcsin, show 1 - ‖mat‖ ^ 2 = ‖axial‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨axis, axisUnit, axisEq⟩ : ∃ axis : Vec dim, ‖axis‖ = 1 ∧ axial = Real.cos beta • axis := by
    rw [cosine]
    by_cases zeroEq : axial = 0
    · refine ⟨EuclideanSpace.single ⟨0, positive⟩ 1, by simp [EuclideanSpace.norm_single], ?_⟩
      simp [zeroEq]
    · exact ⟨‖axial‖⁻¹ • axial, by simp [norm_smul, zeroEq], by simp [smul_smul, zeroEq]⟩
  by_cases zeroEq : mat = 0
  · refine ⟨⟨beta, hb, 0, ⟨by linarith [Real.pi_pos], by positivity⟩, axis, axisUnit, 1⟩, axisEq, ?_⟩
    change mat = conjugate 1 (Real.sin beta • circle 0)
    rw [sine, zeroEq, norm_zero, zero_smul, rotate_one]
  · have unit : ‖‖mat‖⁻¹ • mat‖ = 1 := by simp [norm_smul, zeroEq]
    obtain ⟨label, hl, rotation, equal⟩ := FoldedGraphChamber.unit_presentation _ unit
    refine ⟨⟨beta, hb, label, hl, axis, axisUnit, rotation⟩, axisEq, ?_⟩
    change mat = conjugate rotation (Real.sin beta • circle label)
    rw [sine, rotate_scale, ← equal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr zeroEq), one_smul]

end Cartan.FoldedGraphPresentation
