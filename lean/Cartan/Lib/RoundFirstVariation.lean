import Cartan.Lib.RoundNormalSetup

/-!
First variation of the Hausdorff area of a closed round hypersurface under a normal
graph deformation.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

theorem div_normal_field' {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)}
    {D : Set (Space n)} {b : Space n} (hsph : ∀ y ∈ S, ‖y‖ = 1)
    (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    {y : Space (n + 2)} (hy : y ∈ S) (hXb : X b = y)
    {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u)
    {V : Space (n + 2) → Space (n + 2)} (hV : DifferentiableAt ℝ V y)
    (hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u (X b') • ν (X b')) :
    tangentialDivergence S V y hy = -(u y * mean X b (ν y)) := by
  subst hXb
  exact div_normal_field hsph hS hpar hb hy hν hu hV hVX

theorem isEuclidean_of_closedSurface {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) (r : ℕ∞) (hr : 1 ≤ r) :
    IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin (k + 4))) r (inSpace surface) :=
  isEuclideanSubmanifold_mono (regular_isEuclideanSubmanifold (inSpace_isCompact hsurf.2.1)
    hsurf.2.2) hr le_top

theorem hfin_of_closedSurface {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) :
    ∀ K', IsCompact K' → K' ⊆ (univ : Set (Space (k + 6))) →
      (μHE[k + 4] : Measure (Space (k + 6))) (K' ∩ inSpace surface) < ⊤ := by
  intro K' hK' _
  exact (isEuclideanSubmanifold_hausdorff_finite_pos (k + 4) (k + 6) ⊤ (inSpace surface)
    (regular_isEuclideanSubmanifold (inSpace_isCompact hsurf.2.1) hsurf.2.2)).1 _
    inter_subset_right (hK'.inter_right (inSpace_isCompact hsurf.2.1).isClosed)

theorem admissible_mono {N : ℕ} {r s : ℕ∞} {U K : Set (Space N)} {φ : ℝ → Space N → Space N}
    (h : IsAdmissibleDeformation r U K φ) (hsr : s ≤ r) : IsAdmissibleDeformation s U K φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4.of_le (by exact_mod_cast hsr), h5, h6, h7⟩

theorem normal_deformation_setup {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    {u : Space (k + 6) → ℝ}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (hu : SmoothAlong (k + 4) (inSpace surface) u) :
    ∃ (ũ : Space (k + 6) → ℝ) (Ñ : Space (k + 6) → Space (k + 6)) (K : Set (Space (k + 6)))
      (ε : ℝ), ContDiff ℝ (3 : ℕ) ũ ∧ ContDiff ℝ (3 : ℕ) Ñ ∧ HasCompactSupport ũ ∧
      (∀ y ∈ inSpace surface, ũ y = u y) ∧ (∀ y ∈ inSpace surface, Ñ y = ν y) ∧
      IsCompact K ∧ inSpace surface ⊆ K ∧ 0 < ε ∧
      IsAdmissibleDeformation 3 univ K (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) ∧
      ∀ t, (deformedArea (k + 4) (inSpace surface) K
        (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) t).toReal =
          (hFactor (k + 4) : ℝ) * normalArea surface ν u (ε * t) := by
  set S := inSpace surface
  have hS : IsCompact S := inSpace_isCompact hsurf.2.1
  have hreg : Regular (k + 4) S := hsurf.2.2
  obtain ⟨ũ, hũ, hũc, hũS⟩ := exists_global_extension hS hreg (k := 3) (by norm_num) hu
  obtain ⟨Ñ, hÑ, -, hÑS⟩ := exists_global_extension hS hreg (k := 3) (by norm_num) hν.1
  set K := tsupport ũ ∪ S
  have hK : IsCompact K := hũc.union hS
  have hP := normalPerturbation_contDiff hũ hÑ
  have hPK : ∀ s y, y ∉ K → normalPerturbation ũ Ñ s y = 0 := by
    intro s y hy
    apply normalPerturbation_of_eq_zero
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
  obtain ⟨ε, hε, hadm⟩ := admissible_of_perturbation (k := ((3 : ℕ) : WithTop ℕ∞)) (by norm_num) hP
    (normalPerturbation_zero ũ Ñ) hK hPK
  refine ⟨ũ, Ñ, K, ε, hũ, hÑ, hũc, hũS, hÑS, hK, subset_union_right, hε,
    (hadm 3 (by norm_num)).1, fun t => ?_⟩
  unfold deformedArea
  rw [inter_eq_left.2 (subset_union_right : S ⊆ K), muHE_toReal_eq,
    normalArea_eq hsurf hν]
  congr 3
  apply image_congr
  intro y hy
  simp only [normalPerturbation, hũS y hy, hÑS y hy, add_sub_cancel]

theorem normal_first_variation {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    {u : Space (k + 6) → ℝ}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (hu : SmoothAlong (k + 4) (inSpace surface) u) :
    HasDerivAt (normalArea surface ν u) (firstVariation surface ν u) 0 := by
  obtain ⟨ũ, Ñ, K, ε, hũ, hÑ, hũc, hũS, hÑS, hK, hSK, hε, hadm, hrel⟩ :=
    normal_deformation_setup hsurf hν hu
  set S := inSpace surface
  have hS : IsCompact S := inSpace_isCompact hsurf.2.1
  have hreg : Regular (k + 4) S := hsurf.2.2
  have hsph : ∀ y ∈ S, ‖y‖ = 1 := fun y hy => norm_of_mem_inSpace hy
  set φ : ℝ → Space (k + 6) → Space (k + 6) := fun t y => y + normalPerturbation ũ Ñ (ε * t) y
  have hFV := first_variation_deformedArea (k + 4) 2 S univ K φ
    (isEuclidean_of_closedSurface hsurf 1 le_rfl) (hfin_of_closedSurface hsurf)
    (admissible_mono hadm (by norm_num))
  have hfun : (fun t => (deformedArea (k + 4) S K φ t).toReal) =
      fun t => (hFactor (k + 4) : ℝ) * normalArea surface ν u (ε * t) := funext hrel
  rw [hfun] at hFV
  have hmain := hasDerivAt_of_scaled (hFactor_pos (k + 4)).ne' hε.ne' hFV
  convert hmain using 1
  -- compute the integral
  rw [initialVelocity_normal]
  set f : Space (k + 6) → ℝ := fun y =>
    u y * mean (patchAt (k + 4) S y).chart (patchAt (k + 4) S y).base (ν y)
  have hpt : ∀ y : S, tangentialDivergence S (fun z => (ε * ũ z) • Ñ z) y.1 y.2 =
      -(ε * f y.1) := by
    rintro ⟨y, hy⟩
    obtain ⟨hXb, D, hbD, hpar⟩ := patchAt_spec hreg hy
    have hsm : SmoothAlong (k + 4) S (fun z => ε * u z) := by
      intro point patch hpatch
      exact contDiffAt_const.mul (hu point patch hpatch)
    have hVd : DifferentiableAt ℝ (fun z => (ε * ũ z) • Ñ z) y :=
      ((contDiff_const.mul hũ).smul hÑ).differentiable (by norm_num) y
    have hVX : ∀ᶠ b' in 𝓝 (patchAt (k + 4) S y).base,
        (fun z => (ε * ũ z) • Ñ z) ((patchAt (k + 4) S y).chart b') =
          (fun z => ε * u z) ((patchAt (k + 4) S y).chart b') •
            ν ((patchAt (k + 4) S y).chart b') := by
      filter_upwards [hpar.1.mem_nhds hbD] with b' hb'
      have hmem := chart_mem hpar hb'
      simp only [hũS _ hmem, hÑS _ hmem]
    rw [div_normal_field' hsph hS hpar hbD hy hXb hν hsm hVd hVX]
    simp only [f]
    ring
  have hSmeas : MeasurableSet S := hS.isClosed.measurableSet
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_subtype_comap hSmeas (fun y => -(ε * f y)), integral_neg, integral_const_mul,
    setIntegral_muHE_eq]
  unfold firstVariation
  rw [← cast_dim, setIntegral_sphere_eq (k + 5) _ (by positivity) surface f]
  have hc := (hFactor_pos (k + 4)).ne'
  field_simp
  rfl

end Cartan.RoundVar
