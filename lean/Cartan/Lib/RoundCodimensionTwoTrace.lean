import Cartan.Lib.RoundPatchCalculus

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.Round

private theorem independent_cons_unit {dim amb : ℕ} {tangent : Fin dim → Space amb}
    (indep : LinearIndependent ℝ tangent) (normal : Space amb)
    (unit : ⟪normal, normal⟫_ℝ = 1) (perp : ∀ idx, ⟪tangent idx, normal⟫_ℝ = 0) :
    LinearIndependent ℝ (Fin.cons normal tangent) := by
  apply indep.finCons
  have incl : Submodule.span ℝ (Set.range tangent) ≤ LinearMap.ker (innerₗ _ normal) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨idx, rfl⟩
    exact (real_inner_comm _ _).trans (perp idx)
  intro mem
  have obs : ⟪normal, normal⟫_ℝ = 0 := incl mem
  linarith

theorem codimensionTwo_frame_trace {dim : ℕ} (tangent : Fin dim → Space (dim + 2))
    (radial normal : Space (dim + 2)) (form : LinearMap.BilinForm ℝ (Space (dim + 2)))
    (indep : LinearIndependent ℝ tangent) (rr : ⟪radial, radial⟫_ℝ = 1)
    (nn : ⟪normal, normal⟫_ℝ = 1) (rn : ⟪radial, normal⟫_ℝ = 0)
    (tr : ∀ idx, ⟪tangent idx, radial⟫_ℝ = 0) (tn : ∀ idx, ⟪tangent idx, normal⟫_ℝ = 0) :
    (∑ idx : Fin (dim + 2),
      let vec := axis idx - ⟪axis idx, radial⟫_ℝ • radial - ⟪axis idx, normal⟫_ℝ • normal
      form vec vec) =
      ∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col * form (tangent col) (tangent row) := by
  classical
  let gram := Matrix.gram ℝ tangent
  let dual (row : Fin dim) := ∑ col, gram⁻¹ row col • tangent col
  let proj : Space (dim + 2) →ₗ[ℝ] Space (dim + 2) := LinearMap.id -
    (innerₗ _ radial).smulRight radial - (innerₗ _ normal).smulRight normal
  have proj_apply (vec) : proj vec = vec - ⟪vec, radial⟫_ℝ • radial - ⟪vec, normal⟫_ℝ • normal := by
    change vec - ⟪radial, vec⟫_ℝ • radial - ⟪normal, vec⟫_ℝ • normal = _
    rw [real_inner_comm radial vec, real_inner_comm normal vec]
  have proj_tan (idx) : proj (tangent idx) = tangent idx := by simp [proj_apply, tr, tn]
  have proj_dual (idx) : proj (dual idx) = dual idx := by simp [dual, map_sum, proj_tan]
  have dual_tan (row col) : ⟪dual row, tangent col⟫_ℝ = if row = col then 1 else 0 := by
    have unit : IsUnit gram.det := isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr indep)
    have entry := congrFun (congrFun (Matrix.nonsing_inv_mul gram unit) row) col
    simpa only [dual, sum_inner, real_inner_smul_left, Matrix.mul_apply, Matrix.one_apply, gram,
      Matrix.gram_apply] using entry
  have dual_rad (row) : ⟪dual row, radial⟫_ℝ = 0 := by simp [dual, sum_inner, real_inner_smul_left, tr]
  have dual_norm (row) : ⟪dual row, normal⟫_ℝ = 0 := by simp [dual, sum_inner, real_inner_smul_left, tn]
  let expand : Space (dim + 2) →ₗ[ℝ] Space (dim + 2) := ∑ row, (innerₗ _ (dual row)).smulRight (tangent row)
  have expand_apply (vec) : expand vec = ∑ row, ⟪dual row, vec⟫_ℝ • tangent row := by
    simp [expand, LinearMap.sum_apply]
  have extended := independent_cons_unit indep radial rr tr
  have full := independent_cons_unit extended normal nn (by
    intro idx
    refine Fin.cases ?_ (fun col => ?_) idx
    · simpa using rn
    · simpa using tn col)
  let basis := basisOfLinearIndependentOfCardEqFinrank full (by simp)
  have proj_expand : proj = expand := by
    apply basis.ext
    intro idx
    simp only [basis, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine Fin.cases ?_ (fun row => ?_) idx
    · change proj normal = expand normal
      rw [proj_apply, expand_apply, (real_inner_comm radial normal).trans rn, nn]
      simp [dual_norm]
    · refine Fin.cases ?_ (fun col => ?_) row
      · change proj radial = expand radial
        rw [proj_apply, expand_apply, rr, rn]
        simp [dual_rad]
      · simp [proj_tan, expand_apply, dual_tan, ite_smul]
  have sum_dual (row) : ∑ idx, ⟪dual row, axis idx⟫_ℝ • axis idx = dual row := by
    simpa only [real_inner_comm (dual row), axis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin (dim + 2)) ℝ).sum_repr' (dual row)
  have sum_form (row) : ∑ idx, ⟪dual row, axis idx⟫_ℝ * form (proj (axis idx)) (tangent row) =
      form (dual row) (tangent row) := by
    have eqn := congrArg (fun vec => form (proj vec) (tangent row)) (sum_dual row)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, proj_dual] using eqn
  simp only [← proj_apply]
  calc
    _ = ∑ idx, ∑ row, ⟪dual row, axis idx⟫_ℝ * form (proj (axis idx)) (tangent row) := by
      apply Finset.sum_congr rfl
      intro idx _
      conv_lhs => arg 2; rw [proj_expand, expand_apply]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ row, form (dual row) (tangent row) := by rw [Finset.sum_comm]; simp_rw [sum_form]
    _ = _ := by simp only [dual, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, gram]

end Cartan.Round
