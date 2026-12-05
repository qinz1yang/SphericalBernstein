import Cartan.Lib.RoundCodimensionTwoTrace

noncomputable section

open scoped InnerProductSpace Matrix

namespace Cartan.FrameTangentProjection

open Cartan.Round

def project {amb : ℕ} (radial normal vector : Space amb) :=
  vector - ⟪vector, radial⟫_ℝ • radial - ⟪vector, normal⟫_ℝ • normal

theorem project_pair {amb : ℕ} (radial normal left right : Space amb) :
    ⟪project radial normal left, right⟫_ℝ = ⟪left, project radial normal right⟫_ℝ := by
  simp only [project, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm radial right, real_inner_comm normal right]
  ring

theorem project_twice {amb : ℕ} (radial normal vector : Space amb)
    (rr : ⟪radial, radial⟫_ℝ = 1) (nn : ⟪normal, normal⟫_ℝ = 1) (rn : ⟪radial, normal⟫_ℝ = 0) :
    project radial normal (project radial normal vector) = project radial normal vector := by
  have nr := (real_inner_comm radial normal).trans rn
  simp only [project, inner_sub_left, real_inner_smul_left, rr, nn, rn, nr, mul_one,
    mul_zero, sub_self, sub_zero, zero_smul]

theorem tangentPart_eq {dim : ℕ} {chart : Space dim → Space (dim + 2)} {base : Space dim}
    (radial normal vector : Space (dim + 2)) (indep : LinearIndependent ℝ (first chart base))
    (rr : ⟪radial, radial⟫_ℝ = 1) (nn : ⟪normal, normal⟫_ℝ = 1) (rn : ⟪radial, normal⟫_ℝ = 0)
    (tr : ∀ idx, ⟪first chart base idx, radial⟫_ℝ = 0) (tn : ∀ idx, ⟪first chart base idx, normal⟫_ℝ = 0) :
    tangentPart chart base vector = project radial normal vector := by
  apply ext_inner_right ℝ
  intro test
  let form : LinearMap.BilinForm ℝ (Space (dim + 2)) := (innerₗ _ vector).smulRight (innerₗ _ test)
  have frame := codimensionTwo_frame_trace (first chart base) radial normal form indep rr nn rn tr tn
  have evalForm (left right) : form left right = ⟪vector, left⟫_ℝ * ⟪right, test⟫_ℝ := by
    change ⟪vector, left⟫_ℝ * ⟪test, right⟫_ℝ = _
    rw [real_inner_comm test right]
  change (∑ idx, form (project radial normal (axis idx)) (project radial normal (axis idx))) = _ at frame
  simp_rw [evalForm] at frame
  conv at frame => lhs; enter [2, idx]; rw [← project_pair, project_pair radial normal (axis idx) test]
  have parseval := (EuclideanSpace.basisFun (Fin (dim + 2)) ℝ).sum_inner_mul_inner
    (project radial normal vector) (project radial normal test)
  simp only [EuclideanSpace.basisFun_apply] at parseval
  change (∑ idx, ⟪project radial normal vector, axis idx⟫_ℝ * ⟪axis idx, project radial normal test⟫_ℝ) = _ at parseval
  rw [parseval, ← project_pair, project_twice _ _ _ rr nn rn] at frame
  rw [frame]
  simp only [tangentPart, tangentCoeffs, sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc, real_inner_comm vector]
  rfl

end Cartan.FrameTangentProjection
