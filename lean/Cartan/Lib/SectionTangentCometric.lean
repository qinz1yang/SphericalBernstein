import Cartan.Lib.PhysicalPrincipalOrbitBlocks

noncomputable section

open Set Submodule Matrix
open scoped InnerProductSpace

namespace Cartan.SectionTangentCometric

theorem section_plane {plane : Submodule ℝ (Vec 4)} {radial normal : Vec 4} {velocity : Fin 2 → Vec 4}
    (radial_ne : radial ≠ 0) (perp : ⟪radial, normal⟫_ℝ = 0)
    (radial_orth : ∀ vec ∈ plane, ⟪vec, radial⟫_ℝ = 0) (transverse : normal ∉ plane)
    (included : ∀ index, velocity index ∈ plane) (unit : IsUnit (gram ℝ velocity).det) :
    plane = span ℝ (range velocity) := by
  have low : span ℝ (range velocity) ≤ plane := span_le.mpr (by rintro _ ⟨idx, rfl⟩; exact included idx)
  have high : plane < (ℝ ∙ radial)ᗮ := by
    refine lt_of_le_of_ne (fun vec hv => mem_orthogonal_singleton_iff_inner_left.mpr (radial_orth vec hv)) ?_
    intro equal
    exact transverse (equal ▸ mem_orthogonal_singleton_iff_inner_right.mpr perp)
  have card : Module.finrank ℝ (span ℝ (range velocity)) = 2 :=
    finrank_span_eq_card (det_gram_ne_zero_iff_linearIndependent.mp unit.ne_zero)
  have dims := Submodule.finrank_lt_finrank_of_lt high
  have sumDims := finrank_add_finrank_orthogonal (ℝ ∙ radial)
  rw [finrank_span_singleton radial_ne] at sumDims
  have amb : Module.finrank ℝ (Vec 4) = 4 := by simp [Vec]
  exact (Submodule.eq_of_le_of_finrank_le low (by omega)).symm

theorem squared_norm {size ambient : ℕ} {velocity : Fin size → Vec ambient} {vec : Vec ambient}
    (member : vec ∈ span ℝ (range velocity)) (unit : IsUnit (gram ℝ velocity).det)
    (jet : Coords size) (pairs : ∀ index, ⟪vec, velocity index⟫_ℝ = jet index) :
    ‖vec‖ ^ 2 = quadratic (gram ℝ velocity)⁻¹ jet := by
  obtain ⟨coeff, expansion⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp member
  have system : jet = (gram ℝ velocity) *ᵥ coeff := by
    funext index
    rw [← pairs, real_inner_comm (velocity index) vec, ← expansion]
    simp [Matrix.mulVec, dotProduct, inner_sum, real_inner_smul_right, mul_comm]
  have solution : (gram ℝ velocity)⁻¹ *ᵥ jet = coeff := by
    rw [system, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec]
  rw [quadratic, solution, ← real_inner_self_eq_norm_sq]
  calc
    ⟪vec, vec⟫_ℝ = ⟪vec, ∑ idx, coeff idx • velocity idx⟫_ℝ := congrArg (inner ℝ vec) expansion.symm
    _ = jet ⬝ᵥ coeff := by simp only [inner_sum, real_inner_smul_right, pairs, dotProduct, mul_comm]

end Cartan.SectionTangentCometric
