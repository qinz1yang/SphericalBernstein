import Cartan.Lib.UnitCylinderChartCometric
import Cartan.Lib.AngularCylinderContactHessian

noncomputable section

open Matrix Set Submodule
open scoped InnerProductSpace

namespace Cartan.CylinderTangentGramExpansion

open AngularCylinder

variable {point : Point 6} {columns : Fin 6 → Point 6} {metric : SqMat 6}

theorem pair_sum (vec : Point 6) (weights : Coords 6) (basis : Fin 6 → Point 6) :
    pairing vec (∑ index, weights index • basis index) = ∑ index, weights index * pairing vec (basis index) := by
  rw [← dotLinear_apply]
  simp only [map_sum, map_smul, smul_eq_mul, dotLinear_apply]

theorem pair_sum_left (weights : Coords 6) (basis : Fin 6 → Point 6) (vec : Point 6) :
    pairing (∑ index, weights index • basis index) vec = ∑ index, weights index * pairing (basis index) vec := by
  rw [dot_comm, pair_sum]
  simp only [dot_comm vec]

theorem projected_expansion (unit : ‖point.2‖ = 1) (tangents : ∀ index, IsCylTangent point (columns index))
    (entries : ∀ row col, metric row col = pairing (columns row) (columns col))
    (rank : IsUnit metric.det) (vec : Point 6) :
    tangent point vec = ∑ index, (metric⁻¹ *ᵥ (fun row => pairing (columns row) vec)) index • columns index := by
  let plane := (dotLinear ((0, point.2) : Point 6)).toLinearMap.ker
  have mem (arg : Point 6) : arg ∈ plane ↔ IsCylTangent point arg := by
    change 0 * arg.1 + inner ℝ point.2 arg.2 = 0 ↔ _
    simp only [zero_mul, zero_add, IsCylTangent]
  have proper : plane < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro full
    have inside : ((0, point.2) : Point 6) ∈ plane := full.symm ▸ Submodule.mem_top
    have := (mem _).mp inside
    simpa [IsCylTangent, real_inner_self_eq_norm_sq, unit] using this
  have low : span ℝ (range columns) ≤ plane := span_le.mpr (by
    rintro _ ⟨index, rfl⟩; exact (mem _).mpr (tangents index))
  have mulEq (weights : Coords 6) (row : Fin 6) :
      (metric *ᵥ weights) row = pairing (columns row) (∑ index, weights index • columns index) := by
    simp only [Matrix.mulVec, dotProduct, entries, pair_sum, mul_comm]
  have independent : LinearIndependent ℝ columns := by
    apply Fintype.linearIndependent_iff.mpr
    intro weights zeroSum
    have zeroVec : metric *ᵥ weights = metric *ᵥ 0 := by
      ext row; rw [mulEq, zeroSum, mulVec_zero]; simp [pairing]
    exact congrFun (mulVec_injective_of_det_ne_zero rank.ne_zero zeroVec)
  have dimSpan := finrank_span_eq_card independent
  have dimPlane := Submodule.finrank_lt_finrank_of_lt proper
  have amb : Module.finrank ℝ (Point 6) = 7 := by simp [Point, AngularCylinder.Vector, Module.finrank_prod]
  rw [finrank_top, amb] at dimPlane
  have full := Submodule.eq_of_le_of_finrank_le low (by simp only [Fintype.card_fin] at dimSpan; omega)
  have member : tangent point vec ∈ span ℝ (range columns) := full.symm ▸ (mem _).mpr (tangent_mem unit vec)
  obtain ⟨weights, expansion⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp member
  have system : metric *ᵥ weights = fun row => pairing (columns row) vec := by
    ext row; rw [mulEq, expansion, dot_comm, pairing_tangent (tangents row), dot_comm]
  rw [← system, mulVec_mulVec, nonsing_inv_mul _ rank, one_mulVec, expansion]

theorem length_expansion (entries : ∀ row col, metric row col = pairing (columns row) (columns col))
    (weights : Coords 6) : quadratic metric weights = length (∑ index, weights index • columns index) ^ 2 := by
  rw [length_sq, pair_sum_left]
  simp only [quadratic, Matrix.mulVec, dotProduct, entries, pair_sum, mul_comm]

theorem projected_length_le (unit : ‖point.2‖ = 1) (vec : Point 6) : length (tangent point vec) ≤ length vec := by
  apply (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [length_sq, length_sq, pairing_tangent (tangent_mem unit vec)]
  simp only [pairing, tangent, inner_sub_right, real_inner_smul_right, real_inner_comm vec.2 point.2]
  nlinarith only [sq_nonneg (inner ℝ point.2 vec.2)]

end Cartan.CylinderTangentGramExpansion
