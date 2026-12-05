import Cartan.Lib.RoundPatchCalculus

/-!
Chart-independent mean curvature of a codimension-two surface in Euclidean space cut out by the
unit sphere and a defining function `G`: for any chart `X` with `G ∘ X = 0`, the trace
`tr (g⁻¹ B)` against a unit normal is `∓ |∇G|⁻¹ (Δ G - D²G(y,y) - D²G(ν,ν))`.
-/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.Round

lemma isUnit_det_gram' {m N : ℕ} (F : Fin m → Space N) (hF : LinearIndependent ℝ F) :
    IsUnit (Matrix.gram ℝ F).det :=
  (Matrix.posDef_gram_of_linearIndependent hF).det_pos.ne'.isUnit

lemma sum_inner_axis_mul {N : ℕ} (ℓ : Space N →L[ℝ] ℝ) (u : Space N) :
    ∑ b, ⟪u, axis b⟫_ℝ * ℓ (axis b) = ℓ u := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr u]
  simp [axis, map_sum, map_smul, EuclideanSpace.inner_single_right]

theorem frame_decomposition' {m N : ℕ} (hN : N = m + 2) (F : Fin m → Space N)
    (hF : LinearIndependent ℝ F) (y ν : Space N) (hy : ‖y‖ = 1) (hν : ‖ν‖ = 1)
    (hyν : ⟪y, ν⟫_ℝ = 0) (hFy : ∀ i, ⟪F i, y⟫_ℝ = 0) (hFν : ∀ i, ⟪F i, ν⟫_ℝ = 0) (v : Space N) :
    v = ∑ i, ((Matrix.gram ℝ F)⁻¹ *ᵥ (fun j => ⟪F j, v⟫_ℝ)) i • F i + ⟪v, y⟫_ℝ • y +
      ⟪v, ν⟫_ℝ • ν := by
  set g := Matrix.gram ℝ F with hg
  set c := g⁻¹ *ᵥ (fun j => ⟪F j, v⟫_ℝ) with hc
  set w := v - (∑ i, c i • F i + ⟪v, y⟫_ℝ • y + ⟪v, ν⟫_ℝ • ν) with hw
  have hgc : g *ᵥ c = fun j => ⟪F j, v⟫_ℝ := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gram' F hF),
      Matrix.one_mulVec]
  have hwF : ∀ j, ⟪F j, w⟫_ℝ = 0 := by
    intro j
    have h1 := congrFun hgc j
    simp only [Matrix.mulVec, dotProduct, hg, Matrix.gram, Matrix.of_apply] at h1
    rw [hw, inner_sub_right, inner_add_right, inner_add_right, inner_sum, real_inner_smul_right,
      real_inner_smul_right, hFy, hFν, mul_zero, mul_zero, add_zero, add_zero, ← h1]
    simp only [real_inner_smul_right, mul_comm, sub_self]
  have hwy : ⟪y, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, inner_add_right, inner_add_right, inner_sum, real_inner_smul_right,
      real_inner_smul_right, hyν, real_inner_self_eq_norm_sq, hy]
    have : ∀ i, ⟪y, c i • F i⟫_ℝ = 0 := fun i => by
      rw [real_inner_smul_right, real_inner_comm, hFy, mul_zero]
    simp only [this, Finset.sum_const_zero, real_inner_comm y v]
    ring
  have hwν : ⟪ν, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, inner_add_right, inner_add_right, inner_sum, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm y ν, hyν, real_inner_self_eq_norm_sq, hν]
    have : ∀ i, ⟪ν, c i • F i⟫_ℝ = 0 := fun i => by
      rw [real_inner_smul_right, real_inner_comm, hFν, mul_zero]
    simp only [this, Finset.sum_const_zero, real_inner_comm ν v]
    ring
  have hli : LinearIndependent ℝ (Sum.elim F ![y, ν]) := by
    apply LinearIndependent.sum_type hF
    · apply Orthonormal.linearIndependent
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hyν, real_inner_comm y ν, real_inner_self_eq_norm_sq, hy, hν]
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx1
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx2
      have h0 : ⟪∑ i, a i • F i, ∑ i, b i • (![y, ν] : Fin 2 → Space N) i⟫_ℝ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [real_inner_smul_left, Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
        simp [hFy i, hFν i]
      rw [hb] at h0
      exact inner_self_eq_zero.1 h0
  have hspan : Submodule.span ℝ (range (Sum.elim F ![y, ν])) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace_fin, hN])
  have hw0 : w = 0 := by
    have hmem : w ∈ Submodule.span ℝ (range (Sum.elim F ![y, ν])) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    have h0 : ⟪w, ∑ k, a k • (Sum.elim F ![y, ν]) k⟫_ℝ = 0 := by
      simp only [inner_sum, real_inner_smul_right, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : ∀ i, ⟪w, F i⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact hwF i
      have e2 : ⟪w, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwy
      have e3 : ⟪w, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwν
      simp [e1, e2, e3, inner_add_right, inner_sum, real_inner_smul_right]
    rw [ha] at h0
    exact inner_self_eq_zero.1 h0
  have := sub_eq_zero.1 hw0
  exact this

/-- `∑ᵢⱼ (g⁻¹)ᵢⱼ Q(Fⱼ, Fᵢ)` is the full trace of `Q` minus its values on the two unit normals. -/
theorem gram_trace_eq' {m N : ℕ} (hN : N = m + 2) (F : Fin m → Space N)
    (hF : LinearIndependent ℝ F) (y ν : Space N) (hy : ‖y‖ = 1) (hν : ‖ν‖ = 1)
    (hyν : ⟪y, ν⟫_ℝ = 0) (hFy : ∀ i, ⟪F i, y⟫_ℝ = 0) (hFν : ∀ i, ⟪F i, ν⟫_ℝ = 0)
    (Q : Space N →L[ℝ] Space N →L[ℝ] ℝ) :
    ∑ i, ∑ j, (Matrix.gram ℝ F)⁻¹ i j * Q (F j) (F i) =
      ∑ b, Q (axis b) (axis b) - Q y y - Q ν ν := by
  have hdec := frame_decomposition' hN F hF y ν hy hν hyν hFy hFν
  have hb : ∀ b : Fin N, Q (axis b) (axis b) = ∑ i, ∑ j, (Matrix.gram ℝ F)⁻¹ i j *
      (⟪F j, axis b⟫_ℝ * Q (axis b) (F i)) + ⟪axis b, y⟫_ℝ * Q (axis b) y +
      ⟪axis b, ν⟫_ℝ * Q (axis b) ν := by
    intro b
    have e := congrArg (Q (axis b)) (hdec (axis b))
    rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ b, ⟪axis b, y⟫_ℝ * Q (axis b) y = Q y y := by
    have := sum_inner_axis_mul (Q.flip y) y
    simpa [real_inner_comm] using this
  have h2 : ∑ b, ⟪axis b, ν⟫_ℝ * Q (axis b) ν = Q ν ν := by
    have := sum_inner_axis_mul (Q.flip ν) ν
    simpa [real_inner_comm] using this
  have h3 : ∑ b, ∑ i, ∑ j, (Matrix.gram ℝ F)⁻¹ i j * (⟪F j, axis b⟫_ℝ * Q (axis b) (F i)) =
      ∑ i, ∑ j, (Matrix.gram ℝ F)⁻¹ i j * Q (F j) (F i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have := sum_inner_axis_mul (Q.flip (F i)) (F j)
    simpa using this
  rw [h1, h2, h3]
  ring

/-- If `G ∘ X` vanishes near `base`, then `DG (Xᵢ) = 0` and
`D²G (Xᵢ, Xⱼ) + DG (Xᵢⱼ) = 0`. -/
theorem defining_orders' {m N : ℕ} (X : Space m → Space N) (base : Space m)
    (hX : ContDiffAt ℝ 2 X base) (G : Space N → ℝ) (hG : ContDiffAt ℝ 2 G (X base))
    (hGX : ∀ᶠ b in 𝓝 base, G (X b) = 0) :
    (∀ i, fderiv ℝ G (X base) (first X base i) = 0) ∧
    ∀ row col, fderiv ℝ (fderiv ℝ G) (X base) (first X base row) (first X base col) +
      fderiv ℝ G (X base) (second X base row col) = 0 := by
  have hXe : ∀ᶠ b in 𝓝 base, ContDiffAt ℝ 2 X b := hX.eventually (by simp)
  have hGe : ∀ᶠ b in 𝓝 base, ContDiffAt ℝ 2 G (X b) :=
    hX.continuousAt.tendsto.eventually (hG.eventually (by simp))
  have hzero : ∀ᶠ b in 𝓝 base, ∀ v, fderiv ℝ G (X b) (fderiv ℝ X b v) = 0 := by
    filter_upwards [hXe, hGe, hGX.eventually_nhds] with b hXb hGb hGXb
    intro v
    have h1 : fderiv ℝ (fun b' => G (X b')) b = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hGXb]; simp
    rw [show (fun b' => G (X b')) = G ∘ X from rfl,
      fderiv_comp b (hGb.differentiableAt (by simp)) (hXb.differentiableAt (by simp))] at h1
    have := congrArg (fun L => L v) h1
    simpa using this
  refine ⟨fun i => hzero.self_of_nhds (axis i), fun row col => ?_⟩
  have hc : HasFDerivAt (fun b => fderiv ℝ G (X b))
      ((fderiv ℝ (fderiv ℝ G) (X base)).comp (fderiv ℝ X base)) base := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ G) (X base) :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp base (hX.differentiableAt (by simp)).hasFDerivAt
  have hu : DifferentiableAt ℝ (fun b => fderiv ℝ X b (axis col)) base := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ X) base :=
      (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.clm_apply (differentiableAt_const _)
  have hφ := hc.clm_apply hu.hasFDerivAt
  have hφ0 : fderiv ℝ (fun b => fderiv ℝ G (X b) (fderiv ℝ X b (axis col))) base = 0 := by
    have : (fun b => fderiv ℝ G (X b) (fderiv ℝ X b (axis col))) =ᶠ[𝓝 base] fun _ => (0:ℝ) := by
      filter_upwards [hzero] with b hb
      exact hb _
    rw [this.fderiv_eq]; simp
  rw [hφ.fderiv] at hφ0
  have := congrArg (fun L => L (axis row)) hφ0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at this
  simp only [first, second]
  linarith

lemma sphere_first_order' {m N : ℕ} (X : Space m → Space N) (base : Space m)
    (hX : ContDiffAt ℝ 2 X base) (hsph : ∀ᶠ b in 𝓝 base, ‖X b‖ = 1) (i : Fin m) :
    ⟪X base, first X base i⟫_ℝ = 0 := by
  have h := (defining_orders' X base hX (fun z => ‖z‖ ^ 2 - 1)
    (((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt) (by
      filter_upwards [hsph] with b hb
      simp [hb])).1 i
  have hd : HasFDerivAt (fun z : Space N => ‖z‖ ^ 2 - 1) (2 • innerSL ℝ (X base)) (X base) :=
    (hasStrictFDerivAt_norm_sq (X base)).hasFDerivAt.sub_const 1
  rw [hd.fderiv] at h
  simp at h
  exact h

theorem mean_eq_hessian_trace' {m N : ℕ} (hN : N = m + 2) (X : Space m → Space N)
    (base : Space m) (hX : ContDiffAt ℝ 2 X base) (hinj : Function.Injective (fderiv ℝ X base))
    (hsph : ∀ᶠ b in 𝓝 base, ‖X b‖ = 1)
    (G : Space N → ℝ) (hG : ContDiffAt ℝ 2 G (X base)) (hGX : ∀ᶠ b in 𝓝 base, G (X b) = 0)
    (grad : Space N) (hgrad : ∀ v, fderiv ℝ G (X base) v = ⟪grad, v⟫_ℝ) (hg0 : grad ≠ 0)
    (hgy : ⟪grad, X base⟫_ℝ = 0) (normal : Space N) (hnormal : NormalAt ⟨X, base⟩ normal) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ mean X base normal = -(s / ‖grad‖) *
      (∑ b, fderiv ℝ (fderiv ℝ G) (X base) (axis b) (axis b)
        - fderiv ℝ (fderiv ℝ G) (X base) (X base) (X base)
        - fderiv ℝ (fderiv ℝ G) (X base) (‖grad‖⁻¹ • grad) (‖grad‖⁻¹ • grad)) := by
  obtain ⟨hn1, hn2, hn3⟩ := hnormal
  simp only at hn2 hn3
  set F := first X base with hFdef
  have hF : LinearIndependent ℝ F := by
    have h1 := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ X base : Space m →ₗ[ℝ] Space N) (LinearMap.ker_eq_bot.2 hinj)
    convert h1 using 1
    funext i
    simp [hFdef, first, axis]
  set y := X base with hydef
  have hy : ‖y‖ = 1 := hsph.self_of_nhds
  have hgpos : 0 < ‖grad‖ := norm_pos_iff.2 hg0
  set ν := ‖grad‖⁻¹ • grad with hνdef
  have hν : ‖ν‖ = 1 := by
    rw [hνdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  have hyν : ⟪y, ν⟫_ℝ = 0 := by
    rw [hνdef, real_inner_smul_right, real_inner_comm, hgy, mul_zero]
  obtain ⟨hfirst, hsecond⟩ := defining_orders' X base hX G hG hGX
  have hFy : ∀ i, ⟪F i, y⟫_ℝ = 0 := fun i => by
    rw [real_inner_comm]; exact sphere_first_order' X base hX hsph i
  have hFν : ∀ i, ⟪F i, ν⟫_ℝ = 0 := fun i => by
    rw [hνdef, real_inner_smul_right, real_inner_comm, ← hgrad, hfirst i, mul_zero]
  -- the normal is ± ν
  set s := ⟪normal, ν⟫_ℝ with hs
  have hnormal_eq : normal = s • ν := by
    have h := frame_decomposition' hN F hF y ν hy hν hyν hFy hFν normal
    have hc : (fun j => ⟪F j, normal⟫_ℝ) = 0 := by funext j; exact hn3 j
    rw [hc, Matrix.mulVec_zero] at h
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at h
    rw [real_inner_comm, hn2, zero_smul, zero_add] at h
    exact h
  have hs1 : s = 1 ∨ s = -1 := by
    have : ‖normal‖ = |s| := by rw [hnormal_eq, norm_smul, hν, mul_one, Real.norm_eq_abs]
    rw [hn1] at this
    rcases abs_eq (zero_le_one) |>.1 this.symm with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨s, hs1, ?_⟩
  have hB : ∀ row col, secondForm X base normal row col =
      -(s / ‖grad‖) * fderiv ℝ (fderiv ℝ G) (X base) (F row) (F col) := by
    intro row col
    simp only [secondForm]
    rw [hnormal_eq, hνdef, real_inner_smul_right, real_inner_smul_right, real_inner_comm, ← hgrad]
    have := hsecond row col
    rw [show fderiv ℝ G (X base) (second X base row col) =
      -fderiv ℝ (fderiv ℝ G) (X base) (first X base row) (first X base col) by linarith]
    field_simp
    rfl
  have htrace := gram_trace_eq' hN F hF y ν hy hν hyν hFy hFν (fderiv ℝ (fderiv ℝ G) (X base))
  simp only [mean, shape, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hmet : metric X base = Matrix.gram ℝ F := by
    ext i j; simp [metric, Matrix.gram, hFdef]
  rw [hmet]
  simp only [hB]
  rw [← htrace, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

end Cartan.Round
