import Cartan.Spec.axial_meridian_rank_one_contraction
import Cartan.Lib.AxialLinkGramUpdate
import Cartan.Lib.RoundNormalPatchShell

noncomputable section

open Set Metric Filter
open scoped InnerProductSpace Topology ContDiff Matrix

namespace Cartan.Proof

namespace AxialMeridianRankOneContraction

open Cartan.Round

/-- Sherman-Morrison for a symmetric invertible matrix with a rank-one update, contracted
against a second matrix. -/
theorem rank_one_trace {n : ℕ} (g B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hg : IsUnit g.det) (hsymm : gᵀ = g) (γ δ : ℝ)
    (hcoef : γ - δ - γ * δ * (s ⬝ᵥ (g⁻¹ *ᵥ s)) = 0) (L k : ℝ) (hL : L ≠ 0) :
    Matrix.trace (((L ^ 2)⁻¹ • (g + γ • Matrix.vecMulVec s s))⁻¹ * (k • B)) =
      L ^ 2 * k * (Matrix.trace (g⁻¹ * B) -
        δ * ∑ row, ∑ col, (g⁻¹ *ᵥ s) row * (g⁻¹ *ᵥ s) col * B row col) := by
  set c := g⁻¹ *ᵥ s with hc
  have hgc : g *ᵥ c = s := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]
  have hcg : s ᵥ* g⁻¹ = c := by
    rw [hc, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hsymm]
  have hL2 : (L ^ 2) ≠ 0 := pow_ne_zero 2 hL
  have hinv : ((L ^ 2)⁻¹ • (g + γ • Matrix.vecMulVec s s))⁻¹ =
      (L ^ 2) • (g⁻¹ - δ • Matrix.vecMulVec c c) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hL2, one_smul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_nonsing_inv _ hg,
      Matrix.mul_smul, Matrix.mul_vecMulVec, hgc, Matrix.smul_mul, Matrix.vecMulVec_mul, hcg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (s i * c j) * hcoef
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
  have htr : Matrix.trace (Matrix.vecMulVec c c * B) = ∑ row, ∑ col, c row * c col * B row col := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htr]
  simp only [smul_eq_mul]
  ring

end AxialMeridianRankOneContraction

open Cartan.Round Cartan.Axial Cartan.AxialLinkJacobian Cartan.AxialTraceCharts
open AxialMeridianRankOneContraction

theorem axial_meridian_rank_one_contraction : Cartan.Spec.axial_meridian_rank_one_contraction := by
  intro scale scale_pos scale_le surface point source source_at normal normal_at
  obtain ⟨point_eq, domain, mem, opened, smooth, injective, _, neighborhood, _, image_eq⟩ := source_at
  subst point_eq
  have unit_chart (coord) (coord_mem : coord ∈ domain) : ‖source.chart coord‖ = 1 := by
    have image_mem : source.chart coord ∈ source.chart '' domain := ⟨coord, coord_mem, rfl⟩
    rw [image_eq] at image_mem
    obtain ⟨sphere_point, _, eqn⟩ := image_mem.1
    rw [← eqn]
    exact mem_sphere_zero_iff_norm.mp sphere_point.property
  have diff := (smooth.contDiffAt (opened.mem_nhds mem)).differentiableAt (by simp)
  have indep : LinearIndependent ℝ (first source.chart source.base) := by
    let deriv := (fderiv ℝ source.chart source.base).toLinearMap
    have ker_eq : LinearMap.ker deriv = ⊥ := LinearMap.ker_eq_bot.mpr (injective _ mem)
    change LinearIndependent ℝ (fun idx => deriv (axis idx))
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      axis] using (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent.map' deriv ker_eq
  have radial := tangent_orthogonal_to_radius diff
    (Filter.mem_of_superset (opened.mem_nhds mem) unit_chart)
  have pp : ⟪source.chart source.base, source.chart source.base⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, unit_chart _ mem, one_pow]
  have nn : ⟪normal, normal⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, normal_at.1, one_pow]
  have contraction := axial_gram_contraction (first source.chart source.base)
    (source.chart source.base) normal indep pp nn normal_at.2.1 (fun idx => radial (axis idx))
    normal_at.2.2
  -- notation
  have hgram : metric source.chart source.base = Matrix.gram ℝ (first source.chart source.base) := by
    ext i j
    simp [metric, Matrix.gram_apply]
  have gpos : 0 < (metric source.chart source.base).det := by
    rw [hgram]
    exact (Matrix.posDef_gram_of_linearIndependent indep).det_pos
  have gunit : IsUnit (metric source.chart source.base).det := isUnit_iff_ne_zero.mpr gpos.ne'
  have gsymm : (metric source.chart source.base)ᵀ = metric source.chart source.base := by
    ext i j
    simp [metric, Matrix.transpose_apply, real_inner_comm]
  set s : Fin 5 → ℝ := fun i => axial (first source.chart source.base i) with hs
  have hsc : s ⬝ᵥ ((metric source.chart source.base)⁻¹ *ᵥ s) =
      1 - axial (source.chart source.base) ^ 2 - axial normal ^ 2 := by
    rw [← contraction, ← hgram]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [hs]
    ring
  have hcoeff : tangentCoeffs source.chart source.base (axis (Fin.last 6)) =
      (metric source.chart source.base)⁻¹ *ᵥ s := by
    unfold tangentCoeffs
    congr 1
    ext col
    simp [hs, axis, axial, EuclideanSpace.inner_single_right]
  have hbend : bending source normal = ∑ row, ∑ col,
      ((metric source.chart source.base)⁻¹ *ᵥ s) row *
        ((metric source.chart source.base)⁻¹ *ᵥ s) col *
          secondForm source.chart source.base normal row col := by
    simp only [bending, hcoeff]
  have hmean : mean source.chart source.base normal =
      Matrix.trace ((metric source.chart source.base)⁻¹ * secondForm source.chart source.base normal) :=
    rfl
  -- scalar facts
  have inv_ge : 1 ≤ scale⁻¹ := (one_le_inv₀ scale_pos).mpr scale_le
  have a_nonneg : 0 ≤ scale⁻¹ - 1 := by linarith
  set y := axial (source.chart source.base) with hy
  set b := axial normal with hb
  have b_sq : b ^ 2 ≤ 1 := by
    have h1 : ‖normal (Fin.last 6)‖ ≤ ‖normal‖ := PiLp.norm_apply_le normal (Fin.last 6)
    rw [normal_at.1, Real.norm_eq_abs] at h1
    have h2 : |b| ≤ 1 := h1
    nlinarith [abs_nonneg b, sq_abs b]
  have Q_pos : 0 < 1 + (scale⁻¹ - 1) * y ^ 2 := by
    have := mul_nonneg a_nonneg (sq_nonneg y)
    linarith
  have D_pos : 0 < 1 - (1 - scale) * b ^ 2 := by
    have h3 : (1 - scale) * b ^ 2 ≤ (1 - scale) * 1 :=
      mul_le_mul_of_nonneg_left b_sq (by linarith)
    linarith
  have L_pos : 0 < dilationLength scale y := Real.sqrt_pos.mpr Q_pos
  have L_sq : dilationLength scale y ^ 2 = 1 + (scale⁻¹ - 1) * y ^ 2 := Real.sq_sqrt Q_pos.le
  have N_pos : 0 < normalLength scale b := Real.sqrt_pos.mpr D_pos
  have hG : meridianMetric scale source = (dilationLength scale y ^ 2)⁻¹ •
      (metric source.chart source.base +
        ((scale⁻¹ - 1) / dilationLength scale y ^ 2) • Matrix.vecMulVec s s) := by
    ext i j
    simp only [meridianMetric, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hs, hy]
    ring
  have hcoef : (scale⁻¹ - 1) / dilationLength scale y ^ 2 - (1 - scale) / (1 - (1 - scale) * b ^ 2) -
      (scale⁻¹ - 1) / dilationLength scale y ^ 2 * ((1 - scale) / (1 - (1 - scale) * b ^ 2)) *
        (s ⬝ᵥ ((metric source.chart source.base)⁻¹ *ᵥ s)) = 0 := by
    rw [hsc, L_sq]
    have ha : scale * (scale⁻¹ - 1) = 1 - scale := by
      rw [mul_sub, mul_inv_cancel₀ scale_pos.ne', mul_one]
    have hQ := Q_pos.ne'
    have hD := D_pos.ne'
    generalize scale⁻¹ - 1 = a at ha hQ ⊢
    field_simp
    linear_combination ha
  dsimp only
  rw [hG, rank_one_trace _ _ s gunit gsymm _ _ hcoef _ _ L_pos.ne', hmean, hbend]
  field_simp

end Cartan.Proof
