import Cartan.Lib.RoundStationarySetup

/-!
A minimal closed round hypersurface is stationary for the Hausdorff area.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric Manifold
open scoped ContDiff InnerProductSpace ENNReal NNReal Manifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

/-- A smooth cutoff equal to one on the unit sphere and vanishing near the origin. -/
def shellCut (N : ℕ) : Space N → ℝ := fun y =>
  (⟨3 / 2, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space N)) y -
    (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space N)) y

theorem shellCut_contDiff (N : ℕ) : ContDiff ℝ ∞ (shellCut N) :=
  (ContDiffBump.contDiff _).sub (ContDiffBump.contDiff _)

theorem shellCut_hasCompactSupport (N : ℕ) : HasCompactSupport (shellCut N) :=
  (ContDiffBump.hasCompactSupport _).sub (ContDiffBump.hasCompactSupport _)

theorem shellCut_one {N : ℕ} {y : Space N} (hy : ‖y‖ = 1) : shellCut N y = 1 := by
  unfold shellCut
  rw [ContDiffBump.one_of_mem_closedBall _ (by rw [mem_closedBall, dist_zero_right, hy]; norm_num),
    ContDiffBump.zero_of_le_dist _ (by rw [dist_zero_right, hy]; norm_num)]
  norm_num

theorem shellCut_near_zero (N : ℕ) : ∀ᶠ y in 𝓝 (0 : Space N), shellCut N y = 0 := by
  filter_upwards [ball_mem_nhds (0 : Space N) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  unfold shellCut
  rw [ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall]; rw [mem_ball] at hy; simp only at hy ⊢; linarith),
    ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall]; rw [mem_ball] at hy; simp only at hy ⊢; linarith)]
  norm_num

/-- The ambient perturbation induced by a smooth family of sphere maps. -/
def sphereFamilyPerturbation {m : ℕ} (Φ : ℝ × Cartan.Sphere m → Cartan.Sphere m) (s : ℝ)
    (y : Space (m + 1)) : Space (m + 1) :=
  shellCut (m + 1) y • ((Φ (s, nrm y) : Space (m + 1)) - (nrm y : Space (m + 1)))

theorem sphereFamilyPerturbation_contDiff {m : ℕ} {Φ : ℝ × Cartan.Sphere m → Cartan.Sphere m}
    (hΦ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 m)) (𝓡 m) ∞ Φ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space (m + 1) => sphereFamilyPerturbation Φ q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 = 0
  · have hev : ∀ᶠ q' in 𝓝 q, shellCut (m + 1) q'.2 = 0 := by
      have := shellCut_near_zero (m + 1)
      rw [← hq] at this
      exact continuous_snd.continuousAt.eventually this
    apply (contDiffAt_const (c := (0 : Space (m + 1)))).congr_of_eventuallyEq
    filter_upwards [hev] with q' hq'
    simp [sphereFamilyPerturbation, hq']
  · have h1 := contDiffAt_sphere_family hΦ hq
    have h2 := contDiffAt_sphere_family (Φ := Prod.snd) contMDiff_snd hq
    exact ((shellCut_contDiff (m + 1)).contDiffAt.comp q contDiffAt_snd).smul (h1.sub h2)

theorem sphereFamilyPerturbation_sphere {m : ℕ} (Φ : ℝ × Cartan.Sphere m → Cartan.Sphere m)
    (s : ℝ) (x : Cartan.Sphere m) :
    (x : Space (m + 1)) + sphereFamilyPerturbation Φ s x = Φ (s, x) := by
  have hx : ‖(x : Space (m + 1))‖ = 1 := by simpa using x.2
  unfold sphereFamilyPerturbation
  rw [shellCut_one hx, nrm_sphere, one_smul]
  abel

theorem stationary_of_minimal {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) (hmin : Cartan.Round.Minimal (k + 4) (inSpace surface)) :
    Cartan.stationary surface := by
  set S := inSpace surface
  have hS : IsCompact S := inSpace_isCompact hsurf.2.1
  have hreg : Regular (k + 4) S := hsurf.2.2
  have hsph : ∀ y ∈ S, ‖y‖ = 1 := fun y hy => norm_of_mem_inSpace hy
  have hE := regular_isEuclideanSubmanifold hS hreg
  obtain ⟨hfinE, hposE⟩ := isEuclideanSubmanifold_hausdorff_finite_pos (k + 4) (k + 6) ⊤ S hE
  have hSne : S.Nonempty := hsurf.1.image _
  refine ⟨?_, ?_, ?_⟩
  · rw [area_eq_muH]
    obtain ⟨y, hy⟩ := hSne
    have := hposE y hy univ isOpen_univ (mem_univ _)
    rw [inter_univ] at this
    exact muH_pos_of_muHE_pos this
  · rw [area_eq_muH]
    exact muH_lt_top_of_muHE (hfinE S subset_rfl hS)
  intro flow hflow0 hflow
  set Φ : ℝ × Cartan.Sphere (k + 5) → Cartan.Sphere (k + 5) := fun pair => flow pair.1 pair.2
  obtain ⟨P, hPdef⟩ : ∃ P, P = sphereFamilyPerturbation Φ := ⟨_, rfl⟩
  have hP : ContDiff ℝ ∞ (fun q : ℝ × Space (k + 6) => P q.1 q.2) := by
    rw [hPdef]; exact sphereFamilyPerturbation_contDiff hflow
  have hP0 : ∀ y, P 0 y = 0 := by
    intro y
    simp [hPdef, sphereFamilyPerturbation, Φ, hflow0]
  have hPsph : ∀ s (x : Cartan.Sphere (k + 5)), (x : Space (k + 6)) + P s x = Φ (s, x) := by
    intro s x; rw [hPdef]; exact sphereFamilyPerturbation_sphere Φ s x
  set K := tsupport (shellCut (k + 6))
  have hK : IsCompact K := shellCut_hasCompactSupport (k + 6)
  have hPK : ∀ s y, y ∉ K → P s y = 0 := by
    intro s y hy
    simp [hPdef, sphereFamilyPerturbation, image_eq_zero_of_notMem_tsupport hy]
  have hSK : S ⊆ K := by
    intro y hy
    apply subset_tsupport
    rw [Function.mem_support, shellCut_one (hsph y hy)]
    norm_num
  have himg : ∀ t, Subtype.val '' (flow t '' surface) = (fun y => y + P t y) '' S := by
    intro t
    apply image_sphere_map
    intro x
    exact (hPsph t x).symm
  refine ⟨fun t => ?_, ?_⟩
  · -- finiteness of the area of the image
    rw [area_eq_muH, himg t]
    have hPt : ContDiff ℝ ∞ (P t) := hP.comp (contDiff_prodMk_right t)
    have hPtc : HasCompactSupport (P t) := HasCompactSupport.intro hK (fun y hy => hPK t y hy)
    have hcf : Continuous (fderiv ℝ (P t)) := hPt.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ := hcf.bounded_above_of_compact_support (hPtc.fderiv (𝕜 := ℝ))
    have hG : ContDiff ℝ ∞ (fun y => y + P t y) := contDiff_id.add hPt
    let C' : ℝ≥0 := ⟨1 + |C|, by positivity⟩
    have hbound : ∀ y, ‖fderiv ℝ (fun y => y + P t y) y‖₊ ≤ C' := by
      intro y
      have hd : fderiv ℝ (fun y => y + P t y) y = ContinuousLinearMap.id ℝ _ + fderiv ℝ (P t) y :=
        ((hasFDerivAt_id y).add ((hPt.differentiable (by simp)) y).hasFDerivAt).fderiv
      rw [← NNReal.coe_le_coe, coe_nnnorm, hd]
      show _ ≤ 1 + |C|
      calc ‖ContinuousLinearMap.id ℝ (Space (k + 6)) + fderiv ℝ (P t) y‖
          ≤ ‖ContinuousLinearMap.id ℝ (Space (k + 6))‖ + ‖fderiv ℝ (P t) y‖ := norm_add_le _ _
        _ ≤ 1 + |C| := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact (hC y).trans (le_abs_self C)
    have hlip := lipschitzWith_of_nnnorm_fderiv_le (hG.differentiable (by simp)) hbound
    calc (μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6))) ((fun y => y + P t y) '' S)
        ≤ _ := hlip.hausdorffMeasure_image_le (by positivity) S
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
          (muH_lt_top_of_muHE (hfinE S subset_rfl hS))
  · obtain ⟨ε, hε, hadm⟩ := admissible_of_perturbation (k := ∞) (by simp) hP hP0 hK hPK
    set φ : ℝ → Space (k + 6) → Space (k + 6) := fun t y => y + P (ε * t) y
    have hφ : ContDiff ℝ ∞ (fun q : ℝ × Space (k + 6) => φ q.1 q.2) :=
      contDiff_snd.add (hP.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    have hFV := first_variation_deformedArea (k + 4) 2 S univ K φ
      (isEuclidean_of_closedSurface hsurf 1 le_rfl) (hfin_of_closedSurface hsurf)
      (hadm 2 (WithTop.coe_le_coe.2 le_top)).1
    have hrel : ∀ t, (deformedArea (k + 4) S K φ t).toReal =
        (hFactor (k + 4) : ℝ) * (Cartan.area (flow (ε * t) '' surface)).toReal := by
      intro t
      unfold deformedArea
      rw [inter_eq_left.2 hSK, muHE_toReal_eq, area_eq_muH, himg]
    have hfun : (fun t => (deformedArea (k + 4) S K φ t).toReal) =
        fun t => (hFactor (k + 4) : ℝ) * (fun t => (Cartan.area (flow t '' surface)).toReal)
          (ε * t) := funext hrel
    rw [hfun] at hFV
    have hmain := hasDerivAt_of_scaled (G := fun t => (Cartan.area (flow t '' surface)).toReal)
      (hFactor_pos (k + 4)).ne' hε.ne' hFV
    convert hmain using 1
    -- the first variation vanishes
    have hM2 := isEuclidean_of_closedSurface hsurf 2 (by norm_num)
    set V := initialVelocity φ
    have hV : ContDiff ℝ ∞ V := initialVelocity_contDiff hφ
    have hVK : ∀ x ∉ K, V x = 0 := fun x hx =>
      initialVelocity_of_fixed (fun t => by simp [φ, hPK _ x hx])
    obtain ⟨-, -, hdiv⟩ := submanifold_divergence_identity_compact (k + 4) (k + 6) S K V hM2
      (hV.of_le (by simp)) hK.isClosed hVK (hS.inter_right hK.isClosed)
    have hzero : ∀ y : S, ⟪V y.1, meanCurvature S y.1 y.2⟫_ℝ = 0 := by
      rintro ⟨y, hy⟩
      rw [meanCurvature_of_minimal hsph hS hreg hmin hy, inner_smul_right]
      have hnorm : ∀ t, ‖φ t y‖ = 1 := by
        intro t
        obtain ⟨p, hp, rfl⟩ := hy
        have := hPsph (ε * t) p
        simp only [φ] at this ⊢
        rw [this]
        simpa using (Φ (ε * t, p)).2
      have hd := initialVelocity_eq hφ y
      have := inner_deriv_of_norm_const hd hnorm
      have hφ0 : φ 0 y = y := by simp [φ, hP0]
      rw [hφ0] at this
      have hVy : V y = fderiv ℝ (fun q : ℝ × Space (k + 6) => φ q.1 q.2) (0, y) (1, 0) :=
        hd.deriv
      rw [hVy, this, mul_zero]
    rw [hdiv, integral_congr_ae (Eventually.of_forall hzero)]
    simp

end Cartan.RoundVar
