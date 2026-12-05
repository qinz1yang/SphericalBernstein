import Cartan.Lib.RoundStationaryOfMinimal

/-!
A stationary closed round hypersurface is minimal.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric Manifold
open scoped ContDiff InnerProductSpace ENNReal NNReal Manifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

theorem minimal_of_stationary {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) (hstat : Cartan.stationary surface) :
    Cartan.Round.Minimal (k + 4) (inSpace surface) := by
  intro point patch hpatch ν hν
  by_contra hne
  set S := inSpace surface
  have hS : IsCompact S := inSpace_isCompact hsurf.2.1
  have hreg : Regular (k + 4) S := hsurf.2.2
  have hsph : ∀ y ∈ S, ‖y‖ = 1 := fun y hy => norm_of_mem_inSpace hy
  have hE := regular_isEuclideanSubmanifold hS hreg
  have hM2 := isEuclidean_of_closedSurface hsurf 2 (by norm_num)
  obtain ⟨hfinE, hposE⟩ := isEuclideanSubmanifold_hausdorff_finite_pos (k + 4) (k + 6) ⊤ S hE
  set σ := mean patch.chart patch.base ν
  obtain ⟨hpt, D, hbD, hpar⟩ := hpatch
  have hp : point ∈ S := hpt ▸ chart_mem hpar hbD
  have hHp : meanCurvature S point hp = σ • ν - ((k + 4 : ℕ) : ℝ) • point :=
    meanCurvature_chart' hsph hS hpar hbD hp hpt hν
  have hνν : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν.1]; norm_num
  have hνp : ⟪ν, point⟫_ℝ = 0 := by rw [real_inner_comm, ← hpt]; exact hν.2.1
  -- the test function along the surface
  set g : S → ℝ := fun y => σ * (⟪ν, meanCurvature S y.1 y.2⟫_ℝ +
    ((k + 4 : ℕ) : ℝ) * ⟪ν, (y : Space (k + 6))⟫_ℝ)
  have hg : Continuous g :=
    continuous_const.mul ((continuous_const.inner (continuous_meanCurvature hM2)).add
      (continuous_const.mul (continuous_const.inner continuous_subtype_val)))
  have hgp : g ⟨point, hp⟩ = σ ^ 2 := by
    simp only [g]
    rw [hHp, inner_sub_right, inner_smul_right, inner_smul_right, hνν, hνp]
    ring
  have hσ2 : 0 < σ ^ 2 := by positivity
  obtain ⟨r, hr, hgr⟩ : ∃ r > 0, ∀ y : S, dist (y : Space (k + 6)) point < r → σ ^ 2 / 2 < g y := by
    have hc := Metric.continuousAt_iff.1 (hg.continuousAt (x := ⟨point, hp⟩)) (σ ^ 2 / 2)
      (by positivity)
    obtain ⟨r, hr, hrg⟩ := hc
    refine ⟨r, hr, fun y hy => ?_⟩
    have := hrg (x := y) (by simpa [Subtype.dist_eq] using hy)
    rw [hgp, Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  -- the deformation
  let β : ContDiffBump point := ⟨r / 2, r, by positivity, by linarith⟩
  set f : Space (k + 6) → ℝ := fun y => β y
  have hf : ContDiff ℝ ∞ f := β.contDiff
  set v := σ • ν
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → Space (k + 6) → Space (k + 6),
      P = fun s y => bumpDeform f v s y - y := ⟨_, rfl⟩
  have hP : ContDiff ℝ ∞ (fun q : ℝ × Space (k + 6) => P q.1 q.2) := by
    rw [hPdef]; exact (bumpDeform_contDiff hf v).sub contDiff_snd
  have hP0 : ∀ y, P 0 y = 0 := by intro y; simp [hPdef, bumpDeform_zero]
  set K := tsupport f ∪ S
  have hK : IsCompact K := (β.hasCompactSupport).union hS
  have hPK : ∀ s y, y ∉ K → P s y = 0 := by
    intro s y hy
    have : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
    simp [hPdef, bumpDeform_of_eq_zero v s this]
  have hPG : ∀ s y, y + P s y = bumpDeform f v s y := by intro s y; simp [hPdef]
  have hdiff : ∀ s, Differentiable ℝ (P s) := fun s =>
    (hP.comp (contDiff_prodMk_right s)).differentiable (by simp)
  obtain ⟨ε, hε, hadm⟩ := admissible_of_perturbation (k := ∞) (by simp) hP hP0 hK hPK
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_fderiv (k := ∞) (by simp) hP hP0 hK hPK (c := 1 / 2)
    (by norm_num)
  have hst : ∀ t, |δ / 2 * Real.sin t| < δ := by
    intro t
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)]
    have := Real.abs_sin_le_one t
    nlinarith
  have hhom : ∀ t, ∃ H : Space (k + 6) ≃ₜ Space (k + 6),
      ⇑H = fun y => y + P (δ / 2 * Real.sin t) y := fun t =>
    exists_homeomorph_of_small_fderiv (hdiff _) (fun y => (hsmall _ (hst t) y).le)
  choose H hH using hhom
  have hHG : ∀ t, ⇑(H t) = bumpDeform f v (δ / 2 * Real.sin t) := by
    intro t; rw [hH t]; funext y; exact hPG _ y
  have hHc : ∀ t, ContDiff ℝ ∞ (H t) := by
    intro t; rw [hHG t]; exact (bumpDeform_contDiff hf v).comp (contDiff_const.prodMk contDiff_id)
  have hHbij : ∀ t y, Function.Bijective (fderiv ℝ (H t) y) := by
    intro t y
    rw [hH t]
    exact (bijective_of_small_fderiv (hdiff _) (fun y => (hsmall _ (hst t) y).le)).2 y
  have hHs : ∀ t, ContDiff ℝ ∞ (H t).symm := fun t => contDiff_homeomorph_symm _ (hHc t) (hHbij t)
  have hHn : ∀ t y, ‖H t y‖ = ‖y‖ := by intro t y; rw [hHG t]; exact norm_bumpDeform _ _ _ _
  obtain ⟨flow, hflowval⟩ : ∃ flow : ℝ → Diffeomorph (𝓡 (k + 5)) (𝓡 (k + 5))
      (Cartan.Sphere (k + 5)) (Cartan.Sphere (k + 5)) ∞,
      ∀ t x, ((flow t x : Cartan.Sphere (k + 5)) : Space (k + 6)) =
        bumpDeform f v (δ / 2 * Real.sin t) x :=
    ⟨fun t => sphereDiffeo (H t) (hHc t) (hHs t) (hHn t), fun t x => by
      rw [sphereDiffeo_apply, hHG t]⟩
  have hflow0 : ∀ x, flow 0 x = x := by
    intro x
    apply Subtype.ext
    rw [hflowval]
    simp [bumpDeform_zero]
  have hflowsm : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (k + 5))) (𝓡 (k + 5)) ∞
      (fun pair : ℝ × Cartan.Sphere (k + 5) => flow pair.1 pair.2) := by
    have hF : ContDiff ℝ ∞ (fun q : ℝ × Space (k + 5 + 1) =>
        bumpDeform f v (δ / 2 * Real.sin q.1) q.2) :=
      (bumpDeform_contDiff hf v).comp
        ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).prodMk contDiff_snd)
    have hmem : ∀ t (x : Cartan.Sphere (k + 5)),
        bumpDeform f v (δ / 2 * Real.sin t) (x : Space (k + 5 + 1)) ∈
          sphere (0 : Space (k + 5 + 1)) 1 := by
      intro t x
      rw [mem_sphere_zero_iff_norm, norm_bumpDeform]
      simpa using x.2
    have := contMDiff_sphere_family_of_ambient (m := k + 5) hF hmem
    convert this using 1
    funext pair
    apply Subtype.ext
    exact hflowval pair.1 pair.2
  obtain ⟨-, hderiv⟩ := hstat.2.2 flow hflow0 hflowsm
  -- area of the images
  set A : ℝ → ℝ := fun s =>
    ((μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6))) (bumpDeform f v s '' S)).toReal
  have harea : ∀ t, (Cartan.area (flow t '' surface)).toReal = A (δ / 2 * Real.sin t) := by
    intro t
    rw [area_eq_muH, image_sphere_map _ _ (hflowval t)]
    rfl
  -- the first variation of the deformation
  set φ : ℝ → Space (k + 6) → Space (k + 6) := fun t y => y + P (ε * t) y
  have hφ : ContDiff ℝ ∞ (fun q : ℝ × Space (k + 6) => φ q.1 q.2) :=
    contDiff_snd.add (hP.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  have hFV := first_variation_deformedArea (k + 4) 2 S univ K φ
    (isEuclidean_of_closedSurface hsurf 1 le_rfl) (hfin_of_closedSurface hsurf)
    (hadm 2 (WithTop.coe_le_coe.2 le_top)).1
  have hrel : ∀ t, (deformedArea (k + 4) S K φ t).toReal = (hFactor (k + 4) : ℝ) * A (ε * t) := by
    intro t
    unfold deformedArea
    rw [inter_eq_left.2 (subset_union_right : S ⊆ K), muHE_toReal_eq]
    have himg : φ t '' S = bumpDeform f v (ε * t) '' S := image_congr (fun y _ => hPG _ y)
    rw [himg]
  have hfun : (fun t => (deformedArea (k + 4) S K φ t).toReal) =
      fun t => (hFactor (k + 4) : ℝ) * A (ε * t) := funext hrel
  rw [hfun] at hFV
  have hmain := hasDerivAt_of_scaled (G := A) (hFactor_pos (k + 4)).ne' hε.ne' hFV
  set Dv := ∫ y : S, tangentialDivergence S (initialVelocity φ) y.1 y.2
    ∂(Measure.comap Subtype.val (μHE[k + 4] : Measure (Space (k + 6))))
  have hsin : HasDerivAt (fun t : ℝ => δ / 2 * Real.sin t) (δ / 2 * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).const_mul _
  have hmain' : HasDerivAt A (Dv / ((hFactor (k + 4) : ℝ) * ε)) (δ / 2 * Real.sin 0) := by
    rw [Real.sin_zero, mul_zero]; exact hmain
  have hcomp := hmain'.comp 0 hsin
  have hderiv' : HasDerivAt (A ∘ fun t : ℝ => δ / 2 * Real.sin t) 0 0 := by
    have : (A ∘ fun t : ℝ => δ / 2 * Real.sin t) =
        fun t => (Cartan.area (flow t '' surface)).toReal := by
      funext t; simp only [Function.comp_apply]; rw [harea]
    rw [this]; exact hderiv
  have huniq := hcomp.unique hderiv'
  have hc := (hFactor_pos (k + 4)).ne'
  have hDv : Dv = 0 := by
    rw [Real.cos_zero, mul_one] at huniq
    have h1 : Dv / ((hFactor (k + 4) : ℝ) * ε) = 0 := by
      rcases mul_eq_zero.1 huniq with h | h
      · exact h
      · exfalso; linarith
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact h
    · exfalso; exact mul_ne_zero hc hε.ne' h
  -- the velocity field
  set W := bumpField f v
  have hVeq : initialVelocity φ = fun y => ε • W y := by
    funext y
    unfold initialVelocity
    have h1 := hasDerivAt_bumpDeform f v y
    have h2 : HasDerivAt (fun t : ℝ => ε * t) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
    have h1' : HasDerivAt (fun s => bumpDeform f v s y) (bumpField f v y) (ε * 0) := by
      rw [mul_zero]; exact h1
    have := h1'.scomp 0 h2
    have hφy : (fun t => φ t y) = (fun s => bumpDeform f v s y) ∘ fun t => ε * t := by
      funext t; simp only [Function.comp_apply, φ]; exact hPG _ y
    rw [hφy, this.deriv]
  have hW : ContDiff ℝ ∞ (fun y => ε • W y) := by
    have := (contDiff_const (c := ε)).smul (bumpField_contDiff hf v)
    exact this
  have hWK : ∀ x ∉ K, (fun y => ε • W y) x = 0 := by
    intro x hx
    have : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h))
    simp [W, bumpField, this]
  obtain ⟨-, hint, hdiv⟩ := submanifold_divergence_identity_compact (k + 4) (k + 6) S K
    (fun y => ε • W y) hM2 (hW.of_le (by simp)) hK.isClosed hWK (hS.inter_right hK.isClosed)
  -- pointwise identity
  have hpw : ∀ y : S, ⟪(fun y => ε • W y) y.1, meanCurvature S y.1 y.2⟫_ℝ = ε * (f y.1 * g y) := by
    rintro ⟨y, hy⟩
    have hyn : ‖y‖ = 1 := hsph y hy
    have hyH := inner_self_meanCurvature hsph hS hreg hy
    simp only [W, bumpField, g, v]
    rw [hyn, one_pow, one_smul, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      inner_smul_left, hyH]
    simp only [RCLike.conj_to_real, inner_smul_left, real_inner_comm ν y]
    push_cast
    ring
  have hzero : ∫ y : S, ε * (f y.1 * g y) ∂(Measure.comap Subtype.val
      (μHE[k + 4] : Measure (Space (k + 6)))) = 0 := by
    rw [← integral_congr_ae (Eventually.of_forall hpw)]
    have : Dv = -∫ y : S, ⟪(fun y => ε • W y) y.1, meanCurvature S y.1 y.2⟫_ℝ
        ∂(Measure.comap Subtype.val (μHE[k + 4] : Measure (Space (k + 6)))) := by
      simp only [Dv]; rw [hVeq]; exact hdiv
    rw [hDv] at this
    linarith
  rw [integral_const_mul] at hzero
  have hint' : Integrable (fun y : S => f y.1 * g y)
      (Measure.comap Subtype.val (μHE[k + 4] : Measure (Space (k + 6)))) := by
    have := (hint.congr (Eventually.of_forall hpw)).const_mul ε⁻¹
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    field_simp
  have hnn : 0 ≤ fun y : S => f y.1 * g y := by
    intro y
    by_cases hfy : f y.1 = 0
    · simp [hfy]
    · have hyB : dist (y : Space (k + 6)) point < r := by
        by_contra hc
        exact hfy (β.zero_of_le_dist (by push_neg at hc; exact hc))
      exact mul_nonneg β.nonneg (le_of_lt (lt_trans (by positivity) (hgr y hyB)))
  have hpos : 0 < ∫ y : S, f y.1 * g y ∂(Measure.comap Subtype.val
      (μHE[k + 4] : Measure (Space (k + 6)))) := by
    rw [integral_pos_iff_support_of_nonneg hnn hint']
    have hsub : {y : S | (y : Space (k + 6)) ∈ ball point (r / 2)} ⊆
        Function.support (fun y : S => f y.1 * g y) := by
      intro y hy
      have h1 : f y.1 = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hy)
      have h2 : σ ^ 2 / 2 < g y := hgr y (lt_trans (mem_ball.1 hy) (by linarith))
      simp only [Function.mem_support, h1, one_mul]
      linarith
    have hemb : MeasurableEmbedding (Subtype.val : S → Space (k + 6)) :=
      MeasurableEmbedding.subtype_coe hS.isClosed.measurableSet
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [hemb.comap_apply]
    have : Subtype.val '' {y : S | (y : Space (k + 6)) ∈ ball point (r / 2)} =
        S ∩ ball point (r / 2) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hz, hzb⟩; exact ⟨⟨z, hz⟩, hzb, rfl⟩
    rw [this]
    exact hposE point hp _ isOpen_ball (mem_ball_self (by positivity))
  rcases mul_eq_zero.1 hzero with h | h
  · exact hε.ne' h
  · linarith

end Cartan.RoundVar
