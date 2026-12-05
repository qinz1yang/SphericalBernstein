import Cartan.Lib.EquatorLatitudeImmersion
import Cartan.Lib.EquatorRotationSlopeTrace
import Cartan.Lib.AxialLinkGramUpdate
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open Set Function Filter Topology
open scoped InnerProductSpace Matrix

namespace Cartan.EquatorLatitudeArea

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude

theorem chart_jacobian_ratio {dim : ℕ} {chart : Vec (dim + 4) → Vec (dim + 6)}
    {base : Vec (dim + 4)} {height : Vec (dim + 6) → ℝ}
    (hc : DifferentiableAt ℝ chart base) (hi : Injective (fderiv ℝ chart base))
    (hbase : ∀ᶠ x in 𝓝 base, chart x ∈ inSpace (equator dim))
    (hh : DifferentiableAt ℝ height (chart base)) (hcos : 0 < Real.cos (height (chart base))) :
    (fderiv ℝ (latitudeMap height ∘ chart) base).normDet =
      equatorGraphDensity dim height (chart base) * (fderiv ℝ chart base).normDet := by
  classical
  let point := chart base
  let cosine := Real.cos (height point)
  let normal := equatorUnitNormal dim point
  let dir := normalDirection point normal (height point)
  let deform := latitudeMap height ∘ chart
  let tangent := first chart base
  let coeff := fun idx => fderiv ℝ height point (tangent idx)
  let gram := Matrix.gram ℝ tangent
  have hp : point ∈ inSpace (equator dim) := hbase.self_of_nhds
  have cpos : 0 < cosine := hcos
  have hind : LinearIndependent ℝ tangent := by
    change LinearIndependent ℝ (fun idx => fderiv ℝ chart base (EuclideanSpace.single idx 1))
    have hlin := (EuclideanSpace.basisFun (Fin (dim + 4)) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ chart base).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
    simpa [tangent, first, axis, EuclideanSpace.basisFun_apply, Function.comp_def] using hlin
  have hr (idx) : ⟪tangent idx, point⟫_ℝ = 0 := tangent_orthogonal_to_radius hc
    (hbase.mono (fun x hx => (mem_base.mp hx).1)) _
  have hn (idx) : ⟪tangent idx, normal⟫_ℝ = 0 := tangent_orthogonal_to_equator_axis hc hbase _
  have hd (idx) : ⟪tangent idx, dir⟫_ℝ = 0 := by
    simp only [dir, normalDirection, inner_add_right, real_inner_smul_right, hr, hn, mul_zero, add_zero]
  have pp : ⟪point, point⟫_ℝ = 1 := by simp [(mem_base.mp hp).1]
  have pn : ⟪point, normal⟫_ℝ = 0 := by
    rw [real_inner_comm]; simpa [normal, equatorUnitNormal, axis, EuclideanSpace.inner_single_left, scalar] using (mem_base.mp hp).2
  have nn : ⟪normal, normal⟫_ℝ = 1 := by simp [normal, equatorUnitNormal, axis]
  have dd : ⟪dir, dir⟫_ℝ = 1 := by
    simp only [dir, normalDirection, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, pp, pn, (real_inner_comm point normal).trans pn, nn]
    nlinarith only [Real.sin_sq_add_cos_sq (height point)]
  have hfirst (idx) : first deform base idx = cosine • tangent idx + coeff idx • dir := by
    rw [first, show deform = latitudeMap height ∘ chart from rfl, fderiv_comp base (latitude_differentiableAt hh) hc,
      ContinuousLinearMap.comp_apply, latitude_derivative hh]
    rfl
  have gentry (row col) : Matrix.gram ℝ (first deform base) row col = cosine ^ 2 * gram row col + coeff row * coeff col := by
    simp only [Matrix.gram_apply, hfirst, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hd, (real_inner_comm (tangent col) dir).trans (hd col), dd, gram]
    ring
  have hg : Matrix.gram ℝ (first deform base) = cosine ^ 2 •
      (Matrix.of fun row col => gram row col + (cosine ^ 2)⁻¹ * coeff row * coeff col) := by
    ext row col
    rw [gentry]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; field_simp <;> ring
  have gunit : IsUnit gram.det := isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind)
  have contraction : ∑ row, ∑ col, gram⁻¹ row col * (coeff col * coeff row) = equatorSlopeSq dim height point :=
    slope_trace height hp tangent hind hr hn
  have squareJac (field : Vec (dim + 4) → Vec (dim + 6)) : (fderiv ℝ field base).normDet ^ 2 =
      (Matrix.gram ℝ (first field base)).det := by
    have heq : (fun idx => fderiv ℝ field base ((EuclideanSpace.basisFun (Fin (dim + 4)) ℝ) idx)) = first field base := by
      funext idx; simp [first, axis, EuclideanSpace.basisFun_apply]
    rw [← heq]
    exact LinearMap.normDet_sq_eq_det_gram (fderiv ℝ field base).toLinearMap (EuclideanSpace.basisFun (Fin (dim + 4)) ℝ)
  have radicand : 0 ≤ cosine ^ 2 + equatorSlopeSq dim height point := add_nonneg (sq_nonneg _) (slope_nonneg _ _)
  apply (sq_eq_sq₀ (fderiv ℝ deform base).normDet_nonneg (mul_nonneg (density_pos hcos).le (fderiv ℝ chart base).normDet_nonneg)).mp
  change (fderiv ℝ deform base).normDet ^ 2 = ((cosine ^ (dim + 3) * Real.sqrt (cosine ^ 2 + equatorSlopeSq dim height point)) * (fderiv ℝ chart base).normDet) ^ 2
  rw [squareJac deform, hg, Matrix.det_smul, Fintype.card_fin, AxialLinkJacobian.det_rank_one_metric gram gunit,
    contraction, mul_pow, mul_pow, Real.sq_sqrt radicand, squareJac chart]
  change (cosine ^ 2) ^ ((dim + 3) + 1) * (gram.det * (1 + (cosine ^ 2)⁻¹ * equatorSlopeSq dim height point)) = _ * gram.det
  rw [pow_succ (cosine ^ 2), ← pow_mul, Nat.mul_comm 2 (dim + 3), pow_mul]
  field_simp <;> ring

end Cartan.EquatorLatitudeArea
