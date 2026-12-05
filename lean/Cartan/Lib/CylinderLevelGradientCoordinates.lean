import Cartan.Lib.LevelCylinderGeometry

noncomputable section

open scoped InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

def horizontalMap : Space 7 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := horizontal, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem inner_append_zero (vec : Space 7) (angle : Space 6) :
    ⟪vec, appendReal angle 0⟫_ℝ = ⟪horizontal vec, angle⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  simp [appendReal, horizontal, Fin.snoc_castSucc]
  exact Or.inl (Fin.snoc_last ..)

theorem horizontal_append_zero (angle : Space 6) : horizontal (appendReal angle 0) = angle := by
  ext idx
  simp [horizontal, appendReal, Fin.snoc_castSucc]

theorem ambient_gradient_eval (field : Space 7 → ℝ) (point vec : Space 7) :
    ⟪vec, WithLp.toLp 2 (first field point)⟫_ℝ = fderiv ℝ field point vec := by
  have repr : ∑ idx, vec idx • axis idx = vec := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun (Fin 7) ℝ).sum_repr vec
  have eval := congrArg (fderiv ℝ field point) repr
  simpa only [PiLp.inner_apply, Real.inner_apply, map_sum, map_smul, smul_eq_mul,
    WithLp.ofLp_toLp, first, mul_comm] using eval

theorem productGradient_pair (field : Space 7 → ℝ) (point vec : Space 7) :
    ⟪vec, productGradient field point⟫_ℝ = fderiv ℝ field point vec -
      fderiv ℝ field point (appendReal (horizontal point) 0) * ⟪horizontal vec, horizontal point⟫_ℝ := by
  dsimp only [productGradient]
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (appendReal _ 0) (WithLp.toLp _ _),
    ambient_gradient_eval, ambient_gradient_eval, inner_append_zero]

theorem productGradient_axial (field : Space 7 → ℝ) (point : Space 7) :
    axial (productGradient field point) = first field point (Fin.last 6) := by
  simp [productGradient, axial, appendReal]
  exact Or.inr (Fin.snoc_last ..)

end Cartan.Cylinder
