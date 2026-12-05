import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section

open scoped InnerProductSpace

namespace Cartan.OrthogonalHyperplaneHessianTrace

variable {ambient : Type*} [NormedAddCommGroup ambient] [InnerProductSpace ℝ ambient]
  [FiniteDimensional ℝ ambient]

private theorem diagonal_sum {first last : Type*} [Fintype first] [Fintype last]
    (plane : Submodule ℝ ambient) (form : ambient →L[ℝ] ambient →L[ℝ] ℝ)
    (left : OrthonormalBasis first ℝ plane) (right : OrthonormalBasis last ℝ plane) :
    (∑ index, form (left index) (left index)) = ∑ index, form (right index) (right index) := by
  let riesz := (InnerProductSpace.toDual ℝ ambient).symm.toLinearEquiv.toLinearMap
  let op : plane →ₗ[ℝ] plane := plane.orthogonalProjectionOnto.toLinearMap.comp
    (riesz.comp (form.toLinearMap.comp plane.subtype))
  have diag (vec : plane) : ⟪vec, op vec⟫_ℝ = form vec vec := by
    change ⟪vec, plane.orthogonalProjectionOnto ((InnerProductSpace.toDual ℝ ambient).symm (form vec))⟫_ℝ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  simpa only [diag] using (op.trace_eq_sum_inner left).symm.trans (op.trace_eq_sum_inner right)

theorem exists_normal_trace_tilt {tangent plane : Submodule ℝ ambient} (nested : tangent ≤ plane)
    (codim : Module.finrank ℝ plane = Module.finrank ℝ tangent + 1)
    (form : ambient →L[ℝ] ambient →L[ℝ] ℝ) {ray : ambient} (rayMem : ray ∈ plane) (unitRay : ‖ray‖ = 1) :
    ∃ normal ∈ plane, ‖normal‖ = 1 ∧
      (∑ index, form (stdOrthonormalBasis ℝ plane index) (stdOrthonormalBasis ℝ plane index)) =
        (∑ index, form (stdOrthonormalBasis ℝ tangent index) (stdOrthonormalBasis ℝ tangent index)) +
          form normal normal ∧
      ‖normal - ⟪ray, normal⟫_ℝ • ray‖ ^ 2 = ‖tangent.starProjection ray‖ ^ 2 := by
  classical
  let line := tangentᗮ ⊓ plane
  have rankOne : Module.finrank ℝ line = 1 := Submodule.finrank_add_inf_finrank_orthogonal' nested codim.symm
  let extra := (stdOrthonormalBasis ℝ line) ⟨0, by omega⟩
  let normal : plane := ⟨extra.val, extra.property.2⟩
  let basis := stdOrthonormalBasis ℝ tangent
  let frame (index : Fin (Module.finrank ℝ tangent)) : plane := ⟨basis index, nested (basis index).property⟩
  have orth : Orthonormal ℝ frame := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp basis.orthonormal
  have unit : ‖normal‖ = 1 := (stdOrthonormalBasis ℝ line).orthonormal.norm_eq_one _
  have perp (index) : ⟪normal, frame index⟫_ℝ = 0 :=
    tangent.inner_left_of_mem_orthogonal (basis index).property extra.property.1
  have fullOrth := orthonormal_vecCons_iff.mpr ⟨unit, perp, orth⟩
  let full := OrthonormalBasis.mk fullOrth (fullOrth.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simpa only [Fintype.card_fin] using codim.symm)).ge
  have fullFun : ⇑full = Matrix.vecCons normal frame := OrthonormalBasis.coe_mk _ _
  refine ⟨normal.val, normal.property, unit, ?_, ?_⟩
  · have traceEq := diagonal_sum plane form (stdOrthonormalBasis ℝ plane) full
    rw [fullFun, Fin.sum_univ_succ] at traceEq
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ, add_comm (form normal normal)] using traceEq
  · let inPlane : plane := ⟨ray, rayMem⟩
    have total := full.sum_sq_inner_right inPlane
    rw [fullFun, Fin.sum_univ_succ] at total
    have projected := basis.sum_sq_inner_right (tangent.orthogonalProjectionOnto ray)
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at projected
    change ⟪(normal : ambient), ray⟫_ℝ ^ 2 +
      (∑ index, ⟪(basis index : ambient), ray⟫_ℝ ^ 2) = ‖ray‖ ^ 2 at total
    change (∑ index, ⟪(basis index : ambient), ray⟫_ℝ ^ 2) = ‖tangent.starProjection ray‖ ^ 2 at projected
    rw [projected, unitRay, one_pow] at total
    have unitVal : ‖(normal : ambient)‖ = 1 := unit
    rw [norm_sub_sq_real, norm_smul, unitVal, unitRay, Real.norm_eq_abs, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm ray (normal : ambient)]
    rw [real_inner_comm ray (normal : ambient)] at total
    nlinarith only [total]

end Cartan.OrthogonalHyperplaneHessianTrace
