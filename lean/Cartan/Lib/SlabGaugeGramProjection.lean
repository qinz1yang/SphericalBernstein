import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open Set Submodule Matrix
open scoped InnerProductSpace Matrix

namespace Cartan.SlabGaugeGramProjection

variable {amb : ℕ} {index : Type*} [Fintype index]

theorem span_orthogonal {left : Type*} {right : Type*} (front : left → Vec amb) (back : right → Vec amb)
    (orth : ∀ first second, ⟪front first, back second⟫_ℝ = 0) :
    Disjoint (span ℝ (range front)) (span ℝ (range back)) := by
  apply Submodule.IsOrtho.disjoint
  apply Submodule.isOrtho_iff_le.mpr
  apply span_le.mpr
  rintro _ ⟨first, rfl⟩
  have allBack : span ℝ (range back) ≤ (ℝ ∙ front first)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨second, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mpr (orth first second)
  intro other hother
  exact (real_inner_comm ..).trans (mem_orthogonal_singleton_iff_inner_right.mp (allBack hother))

theorem squared_projection (tangent : Submodule ℝ (Vec amb)) (meridian : Fin 2 → Vec amb)
    (orbit : index → Vec amb) (ray : Vec amb) (slope : Coords 2)
    (meridian_rank : LinearIndependent ℝ meridian) (orbit_rank : LinearIndependent ℝ orbit)
    (mixed : ∀ first second, ⟪meridian first, orbit second⟫_ℝ = 0)
    (size : Module.finrank ℝ tangent = 2 + Fintype.card index)
    (meridian_mem : ∀ first, meridian first ∈ tangent) (orbit_mem : ∀ second, orbit second ∈ tangent)
    (meridian_pair : ∀ first, ⟪meridian first, ray⟫_ℝ = slope first)
    (orbit_pair : ∀ second, ⟪orbit second, ray⟫_ℝ = 0) :
    ‖tangent.starProjection ray‖ ^ 2 = quadratic (gram ℝ meridian)⁻¹ slope := by
  classical
  let metric := gram ℝ meridian
  let coeff := metric⁻¹ *ᵥ slope
  let projected := ∑ first, coeff first • meridian first
  have invertible : IsUnit metric.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr meridian_rank)
  have solve : metric *ᵥ coeff = slope := by
    rw [show coeff = metric⁻¹ *ᵥ slope from rfl, mulVec_mulVec, mul_nonsing_inv _ invertible, one_mulVec]
  have pairs (first : Fin 2) : ⟪meridian first, projected⟫_ℝ = slope first := by
    simpa only [projected, inner_sum, real_inner_smul_right, metric, mulVec, dotProduct, gram_apply, mul_comm]
      using congrFun solve first
  let family := Sum.elim meridian orbit
  have spans : span ℝ (range family) = tangent := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨first | second, rfl⟩
      · exact meridian_mem first
      · exact orbit_mem second
    · rw [finrank_span_eq_card (meridian_rank.sum_type orbit_rank (span_orthogonal _ _ mixed)), size]
      simp
  have projection : tangent.starProjection ray = projected := by
    apply tangent.eq_starProjection_of_mem_orthogonal
    · exact tangent.sum_mem fun first _ => tangent.smul_mem _ (meridian_mem first)
    · have bound : span ℝ (range family) ≤ (ℝ ∙ (ray - projected))ᗮ := by
        apply span_le.mpr
        rintro _ ⟨first | second, rfl⟩
        · apply mem_orthogonal_singleton_iff_inner_left.mpr
          simp only [family, Sum.elim_inl, inner_sub_right, meridian_pair, pairs, sub_self]
        · apply mem_orthogonal_singleton_iff_inner_left.mpr
          change ⟪orbit second, ray - projected⟫_ℝ = 0
          simp only [projected, inner_sub_right, orbit_pair, inner_sum, real_inner_smul_right,
            fun first => (real_inner_comm (meridian first) (orbit second)).trans (mixed first second),
            mul_zero, Finset.sum_const_zero, sub_self]
      intro test htest
      rw [← spans] at htest
      exact mem_orthogonal_singleton_iff_inner_left.mp (bound htest)
  rw [projection, ← real_inner_self_eq_norm_sq]
  calc
    ⟪projected, projected⟫_ℝ = ∑ first, coeff first * slope first := by
      change ⟪∑ first, coeff first • meridian first, projected⟫_ℝ = _
      simp only [sum_inner, real_inner_smul_left, pairs]
    _ = _ := by simp only [quadratic, dotProduct, coeff, metric, mul_comm]

end Cartan.SlabGaugeGramProjection
