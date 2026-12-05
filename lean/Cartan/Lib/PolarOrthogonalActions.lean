import Cartan.Lib.CartanOrbitSection

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.Polar

theorem exists_axial_orthogonal {dim : ℕ} (source target : Vec dim)
    (hnorm : ‖source‖ = ‖target‖) :
    ∃ orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ,
      WithLp.toLp 2 (orthogonal.val.mulVec source.ofLp) = target := by
  let reflect := (ℝ ∙ (source - target))ᗮ.reflection
  let basis := EuclideanSpace.basisFun (Fin dim) ℝ
  refine ⟨⟨reflect.toMatrix basis.toBasis basis.toBasis,
    reflect.toMatrix_mem_unitaryGroup basis basis⟩, ?_⟩
  have hmul := LinearMap.toMatrix_mulVec_repr basis.toBasis basis.toBasis reflect.toLinearMap source
  have hrepr (vector : Vec dim) : (basis.toBasis.repr vector : Fin dim → ℝ) = vector.ofLp := by
    funext index
    simp [basis, EuclideanSpace.basisFun_repr]
  rw [hrepr, hrepr] at hmul
  change WithLp.toLp 2 ((reflect.toLinearMap.toMatrix basis.toBasis basis.toBasis).mulVec _) = _
  rw [hmul, WithLp.toLp_ofLp]
  exact Submodule.reflection_sub hnorm

theorem norm_axial_orthogonal {dim : ℕ} (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ)
    (vector : Vec dim) : ‖WithLp.toLp 2 (orthogonal.val.mulVec vector.ofLp)‖ = ‖vector‖ := by
  have inner_eq (point : Vec dim) : ‖point‖ ^ 2 = point.ofLp ⬝ᵥ point.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [inner_eq, inner_eq, WithLp.ofLp_toLp]
  conv_lhs => lhs; rw [← Matrix.vecMul_transpose orthogonal.val]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp orthogonal.property, Matrix.one_mulVec]

private theorem frobenius_sq_trace (matrix : Mat) : ‖matrix‖ ^ 2 = (matrix * matrixᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

theorem norm_polar_conjugate (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (matrix : traceFree) : ‖conjugate rotation matrix‖ = ‖matrix‖ := by
  have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp rotation.property).1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖rotation.val * matrix.val * rotation.valᵀ‖ ^ 2 = ‖matrix.val‖ ^ 2
  rw [frobenius_sq_trace, frobenius_sq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [← Matrix.mul_assoc, horth, Matrix.mul_one]
  rw [Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc, horth, Matrix.one_mul]
  rw [Matrix.mul_assoc matrix.val rotation.valᵀ rotation.val, horth, Matrix.mul_one]

theorem norm_polar_act {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Vec (dim + 6)) :
    ‖act rotation orthogonal point‖ = ‖point‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold act
  rw [(coordinates dim).symm.norm_map, ← (coordinates dim).norm_map point]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point)]
  change ‖WithLp.toLp 2 (orthogonal.val.mulVec _)‖ ^ 2 + ‖WithLp.toLp 2 (_, _)‖ ^ 2 = _
  rw [norm_axial_orthogonal, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 (coordinates dim point).snd]
  change _ + (‖conjugate rotation _‖ ^ 2 + _) = _
  rw [norm_polar_conjugate]
  rfl

end Cartan.Polar
