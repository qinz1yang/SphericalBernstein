import Cartan.Lib.RoundSphereFlow

/-!
Sphere diffeomorphisms from norm-preserving small perturbations of the identity, and an
explicit norm-preserving deformation with prescribed tangential initial velocity.
-/

noncomputable section

open Set Filter Topology Metric Manifold
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Cartan.RoundVar

open Cartan.Round

section Homeo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_homeomorph_of_small_fderiv {Q : E → E} (hQ : Differentiable ℝ Q)
    (hsmall : ∀ y, ‖fderiv ℝ Q y‖ ≤ 1 / 2) :
    ∃ H : E ≃ₜ E, ⇑H = fun y => y + Q y := by
  have hlip : ∀ x y, ‖Q x - Q y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ => hQ z)
      (fun z _ => hsmall z) convex_univ (mem_univ y) (mem_univ x)
  let f' : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have happrox : ApproximatesLinearOn (fun y => y + Q y) (f' : E →L[ℝ] E) univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have : (x + Q x) - (y + Q y) - (f' : E →L[ℝ] E) (x - y) = Q x - Q y := by
      simp [f']; abel
    rw [this]
    simpa using hlip x y
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) < (‖((f'.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊)⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((f'.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊ = 1 := by simp [f']
      rw [this, inv_one]
      norm_num
  exact ⟨happrox.toHomeomorph _ hc, rfl⟩

/-- Smoothness of the inverse of a smooth homeomorphism with bijective derivatives. -/
theorem contDiff_homeomorph_symm (H : E ≃ₜ E) (hH : ContDiff ℝ ∞ H)
    (hbij : ∀ y, Function.Bijective (fderiv ℝ H y)) : ContDiff ℝ ∞ H.symm := by
  let f₀' : E → E ≃L[ℝ] E := fun a =>
    (LinearEquiv.ofBijective (fderiv ℝ H a).toLinearMap (hbij a)).toContinuousLinearEquiv
  apply H.contDiff_symm (f₀' := f₀') _ hH
  intro a
  have : ((f₀' a : E ≃L[ℝ] E) : E →L[ℝ] E) = fderiv ℝ H a := by
    ext v; rfl
  rw [this]
  exact (hH.differentiable (by simp) a).hasFDerivAt

end Homeo

variable {m : ℕ}

theorem norm_homeomorph_symm (H : Space (m + 1) ≃ₜ Space (m + 1)) (hnorm : ∀ y, ‖H y‖ = ‖y‖)
    (z : Space (m + 1)) : ‖H.symm z‖ = ‖z‖ := by
  have h1 := hnorm (H.symm z)
  rw [H.apply_symm_apply] at h1
  exact h1.symm

theorem homeo_mem_sphere (H : Space (m + 1) ≃ₜ Space (m + 1)) (hnorm : ∀ y, ‖H y‖ = ‖y‖)
    (x : Cartan.Sphere m) : H (x : Space (m + 1)) ∈ sphere (0 : Space (m + 1)) 1 := by
  rw [mem_sphere_zero_iff_norm, hnorm]; simpa using x.2

/-- The sphere diffeomorphism induced by a norm-preserving smooth homeomorphism. -/
def sphereDiffeo (H : Space (m + 1) ≃ₜ Space (m + 1)) (hH : ContDiff ℝ ∞ H)
    (hHs : ContDiff ℝ ∞ H.symm) (hnorm : ∀ y, ‖H y‖ = ‖y‖) :
    Diffeomorph (𝓡 m) (𝓡 m) (Cartan.Sphere m) (Cartan.Sphere m) ∞ where
  toFun := Set.codRestrict (fun x : Cartan.Sphere m => H x) _ (homeo_mem_sphere H hnorm)
  invFun := Set.codRestrict (fun x : Cartan.Sphere m => H.symm x) _
    (homeo_mem_sphere H.symm (norm_homeomorph_symm H hnorm))
  left_inv x := Subtype.ext (H.symm_apply_apply _)
  right_inv x := Subtype.ext (H.apply_symm_apply _)
  contMDiff_toFun := (hH.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
  contMDiff_invFun := (hHs.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _

theorem sphereDiffeo_apply (H : Space (m + 1) ≃ₜ Space (m + 1)) (hH : ContDiff ℝ ∞ H)
    (hHs : ContDiff ℝ ∞ H.symm) (hnorm : ∀ y, ‖H y‖ = ‖y‖) (x : Cartan.Sphere m) :
    ((sphereDiffeo H hH hHs hnorm x : Cartan.Sphere m) : Space (m + 1)) = H x := rfl

theorem contMDiff_sphere_family_of_ambient {F : ℝ → Space (m + 1) → Space (m + 1)}
    (hF : ContDiff ℝ ∞ (fun q : ℝ × Space (m + 1) => F q.1 q.2))
    (hmem : ∀ t (x : Cartan.Sphere m), F t x ∈ sphere (0 : Space (m + 1)) 1) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (𝓡 m) ∞
      (fun pair : ℝ × Cartan.Sphere m => (⟨F pair.1 pair.2, hmem pair.1 pair.2⟩ : Cartan.Sphere m)) := by
  have hmap : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 m)) 𝓘(ℝ, Space (m + 1)) ∞
      (fun pair : ℝ × Cartan.Sphere m => F pair.1 pair.2) :=
    hF.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))
  exact hmap.codRestrict_sphere (fun pair => hmem pair.1 pair.2)

/-! ### The explicit deformation -/

section Bump

variable {N : ℕ}

/-- The tangential field `f(y) (|y|² v - ⟨v,y⟩ y)`. -/
def bumpField (f : Space N → ℝ) (v : Space N) (y : Space N) : Space N :=
  f y • (‖y‖ ^ 2 • v - ⟪v, y⟫_ℝ • y)

/-- The quantity `|W|² / |y|²`. -/
def bumpQ (f : Space N → ℝ) (v : Space N) (y : Space N) : ℝ :=
  f y ^ 2 * (‖y‖ ^ 2 * ‖v‖ ^ 2 - ⟪v, y⟫_ℝ ^ 2)

def bumpDeform (f : Space N → ℝ) (v : Space N) (s : ℝ) (y : Space N) : Space N :=
  (Real.sqrt (1 + s ^ 2 * bumpQ f v y))⁻¹ • (y + s • bumpField f v y)

theorem bumpQ_nonneg (f : Space N → ℝ) (v y : Space N) : 0 ≤ bumpQ f v y := by
  unfold bumpQ
  apply mul_nonneg (sq_nonneg _)
  have h := abs_real_inner_le_norm v y
  have h2 : ⟪v, y⟫_ℝ ^ 2 ≤ (‖v‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [h2]

theorem one_add_bumpQ_pos (f : Space N → ℝ) (v y : Space N) (s : ℝ) :
    0 < 1 + s ^ 2 * bumpQ f v y := by
  have := bumpQ_nonneg f v y
  positivity

theorem inner_bumpField (f : Space N → ℝ) (v y : Space N) : ⟪y, bumpField f v y⟫_ℝ = 0 := by
  unfold bumpField
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v y]
  ring

theorem norm_bumpField_sq (f : Space N → ℝ) (v y : Space N) :
    ‖bumpField f v y‖ ^ 2 = ‖y‖ ^ 2 * bumpQ f v y := by
  unfold bumpField bumpQ
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (‖y‖ ^ 2 • v - _)]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y v]
  simp only [RCLike.conj_to_real]
  ring

theorem norm_bumpDeform (f : Space N → ℝ) (v : Space N) (s : ℝ) (y : Space N) :
    ‖bumpDeform f v s y‖ = ‖y‖ := by
  unfold bumpDeform
  have hpos := one_add_bumpQ_pos f v y s
  have hsq : ‖y + s • bumpField f v y‖ ^ 2 = ‖y‖ ^ 2 * (1 + s ^ 2 * bumpQ f v y) := by
    rw [norm_add_sq_real, inner_smul_right, inner_bumpField, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, norm_bumpField_sq]
    ring
  have hn : ‖y + s • bumpField f v y‖ = ‖y‖ * Real.sqrt (1 + s ^ 2 * bumpQ f v y) := by
    rw [← Real.sqrt_sq (norm_nonneg (y + s • bumpField f v y)), hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hpos)]
  field_simp

theorem bumpDeform_zero (f : Space N → ℝ) (v : Space N) (y : Space N) : bumpDeform f v 0 y = y := by
  simp [bumpDeform]

theorem bumpDeform_of_eq_zero {f : Space N → ℝ} (v : Space N) (s : ℝ) {y : Space N} (hy : f y = 0) :
    bumpDeform f v s y = y := by
  simp [bumpDeform, bumpField, bumpQ, hy]

theorem bumpField_contDiff {f : Space N → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space N) :
    ContDiff ℝ ∞ (bumpField f v) := by
  unfold bumpField
  exact hf.smul ((contDiff_norm_sq ℝ).smul contDiff_const |>.sub
    ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id))

theorem bumpQ_contDiff {f : Space N → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space N) :
    ContDiff ℝ ∞ (bumpQ f v) := by
  unfold bumpQ
  exact (hf.pow 2).mul (((contDiff_norm_sq ℝ).mul contDiff_const).sub
    ((contDiff_const.inner ℝ contDiff_id).pow 2))

theorem bumpDeform_contDiff {f : Space N → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space N) :
    ContDiff ℝ ∞ (fun q : ℝ × Space N => bumpDeform f v q.1 q.2) := by
  unfold bumpDeform
  have hq : ContDiff ℝ ∞ (fun q : ℝ × Space N => 1 + q.1 ^ 2 * bumpQ f v q.2) :=
    contDiff_const.add ((contDiff_fst.pow 2).mul ((bumpQ_contDiff hf v).comp contDiff_snd))
  have hs : ContDiff ℝ ∞ (fun q : ℝ × Space N => Real.sqrt (1 + q.1 ^ 2 * bumpQ f v q.2)) :=
    hq.sqrt (fun q => (one_add_bumpQ_pos f v q.2 q.1).ne')
  have hi : ContDiff ℝ ∞ (fun q : ℝ × Space N => (Real.sqrt (1 + q.1 ^ 2 * bumpQ f v q.2))⁻¹) :=
    hs.inv (fun q => (Real.sqrt_pos.2 (one_add_bumpQ_pos f v q.2 q.1)).ne')
  exact hi.smul (contDiff_snd.add (contDiff_fst.smul ((bumpField_contDiff hf v).comp contDiff_snd)))

theorem hasDerivAt_bumpDeform (f : Space N → ℝ) (v : Space N) (y : Space N) :
    HasDerivAt (fun s => bumpDeform f v s y) (bumpField f v y) 0 := by
  unfold bumpDeform
  set q := bumpQ f v y
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * q) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const q).const_add 1
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * q)) 0 0 := by
    have := h1.sqrt (by simp)
    simpa using this
  have h3 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * q))⁻¹) 0 0 := by
    have := (hasDerivAt_inv (x := Real.sqrt (1 + (0 : ℝ) ^ 2 * q)) (by simp)).comp (0 : ℝ) h2
    convert this using 1 <;> first | rfl | simp
  have h4 : HasDerivAt (fun s : ℝ => y + s • bumpField f v y) (bumpField f v y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bumpField f v y)).const_add y
  convert h3.smul h4 using 1 <;> first | rfl | simp

end Bump

end Cartan.RoundVar
