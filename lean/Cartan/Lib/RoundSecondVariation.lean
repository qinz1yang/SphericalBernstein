import Cartan.Lib.RoundLaplaceChart
import Cartan.Lib.RoundMinimalOfStationary

/-!
Second variation of the Hausdorff area of a stationary closed round hypersurface under a normal
graph deformation: it equals minus the Jacobi pairing.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal NNReal Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

theorem initialAcceleration_normal {N : ℕ} (ũ : Space N → ℝ) (Ñ : Space N → Space N) (ε : ℝ) :
    initialAcceleration (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) =
      fun y => -(ε * ũ y) ^ 2 • y := by
  funext y
  unfold initialAcceleration
  have h1 : (fun t => deriv (fun s => y + normalPerturbation ũ Ñ (ε * s) y) t) =
      fun t => (ε * ũ y) • (-(Real.sin (ε * t * ũ y)) • y + Real.cos (ε * t * ũ y) • Ñ y) := by
    funext t
    exact (hasDerivAt_normalPerturbation ũ Ñ ε y t).deriv
  rw [h1]
  have ha : HasDerivAt (fun t => ε * t * ũ y) (ε * ũ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).mul_const (ũ y)
  have hc := (Real.hasDerivAt_cos (ε * 0 * ũ y)).comp (0 : ℝ) ha
  have hs := (Real.hasDerivAt_sin (ε * 0 * ũ y)).comp (0 : ℝ) ha
  have h : HasDerivAt
      (fun t => (ε * ũ y) • (-(Real.sin (ε * t * ũ y)) • y + Real.cos (ε * t * ũ y) • Ñ y))
      ((ε * ũ y) • (-(Real.cos (ε * 0 * ũ y) * (ε * ũ y)) • y +
        (-Real.sin (ε * 0 * ũ y) * (ε * ũ y)) • Ñ y)) 0 :=
    (((hs.neg).smul_const y).add (hc.smul_const (Ñ y))).const_smul (ε * ũ y)
  rw [h.deriv]
  simp only [mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, mul_one,
    smul_zero, add_zero, neg_mul, one_mul]
  rw [smul_smul]
  congr 1
  ring

theorem svi_normal_chart {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)}
    {D : Set (Space n)} {b : Space n} (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S)
    (hpar : ParametrizesOn S X D) (hb : b ∈ D) (hy : X b ∈ S)
    {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u)
    {ũ : Space (n + 2) → ℝ} {Ñ : Space (n + 2) → Space (n + 2)}
    (hũ : ContDiff ℝ (3 : ℕ) ũ) (hÑ : ContDiff ℝ (3 : ℕ) Ñ)
    (hũS : ∀ z ∈ S, ũ z = u z) (hÑS : ∀ z ∈ S, Ñ z = ν z) (ε : ℝ)
    (hmean : mean X b (ν (X b)) = 0) :
    secondVariationIntegrand S (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) (X b) hy =
      ε ^ 2 * ((tangentialDivergence S (fun z => ũ z • gradE ũ z) (X b) hy +
        ⟪ũ (X b) • gradE ũ (X b), meanCurvature S (X b) hy⟫_ℝ) -
          u (X b) * jacobi X b (ν (X b)) (u ∘ X)) := by
  have hũd : Differentiable ℝ ũ := hũ.differentiable (by norm_num)
  have hÑd : Differentiable ℝ Ñ := hÑ.differentiable (by norm_num)
  set u' : Space (n + 2) → ℝ := fun z => ε * u z
  have hu' : SmoothAlong n S u' := fun point patch hpatch =>
    contDiffAt_const.mul (hu point patch hpatch)
  set V : Space (n + 2) → Space (n + 2) := fun z => (ε * ũ z) • Ñ z
  have hV : DifferentiableAt ℝ V (X b) := ((hũd.const_mul ε).smul hÑd) _
  have hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u' (X b') • ν (X b') := by
    filter_upwards [hpar.1.mem_nhds hb] with b' hb'
    have hm := chart_mem hpar hb'
    simp only [V, u', hũS _ hm, hÑS _ hm]
  have hu'X : ∀ v, fderiv ℝ (u' ∘ X) b v = ε * fderiv ℝ (u ∘ X) b v := by
    intro v
    have huX : DifferentiableAt ℝ (u ∘ X) b :=
      (hu _ _ (chart_patchAt hpar hb)).differentiableAt (by simp)
    have : u' ∘ X = fun b' => ε * (u ∘ X) b' := rfl
    rw [this, fderiv_const_mul huX]
    rfl
  have hyu : ũ (X b) = u (X b) := hũS _ hy
  unfold secondVariationIntegrand
  simp only []
  rw [initialVelocity_normal, initialAcceleration_normal]
  have hT1 : tangentialDivergence S (fun y => -(ε * ũ y) ^ 2 • y) (X b) hy =
      (n : ℝ) * (-(ε * u (X b)) ^ 2) := by
    rw [div_radial (c := fun z => -(ε * ũ z) ^ 2) hsph hS hpar hb hy
      ((((hũd.const_mul ε) _).pow 2).neg), hyu]
  have hT2 : tangentialDivergence S V (X b) hy = 0 := by
    rw [div_normal_field hsph hS hpar hb hy hν hu' hV hVX, hmean, mul_zero, neg_zero]
  have hT3 := sum_normalPart_sq hsph hS hpar hb hy hν hu' hV hVX
  have hT4 := sum_cross_normal_field hsph hS hpar hb hy hν hu' hV hVX
  have hQ := div_grad_identity hsph hS hpar hb hy hν hu hũ hũS
  change tangentialDivergence S (fun y => -(ε * ũ y) ^ 2 • y) (X b) hy +
      tangentialDivergence S V (X b) hy ^ 2 +
      ∑ i, ‖normalPart S (X b) hy (fderiv ℝ V (X b) (tangentFrame S (X b) hy i))‖ ^ 2 -
      ∑ i, ∑ j, ⟪tangentFrame S (X b) hy i, fderiv ℝ V (X b) (tangentFrame S (X b) hy j)⟫_ℝ *
        ⟪tangentFrame S (X b) hy j, fderiv ℝ V (X b) (tangentFrame S (X b) hy i)⟫_ℝ = _
  rw [hT1, hT2, hT3, hT4, hQ]
  simp_rw [hu'X]
  unfold jacobi
  simp only [Function.comp_apply, u']
  have hsum : ∑ i, ∑ j, (metric X b)⁻¹ i j * (ε * fderiv ℝ (u ∘ X) b (ee i) *
      (ε * fderiv ℝ (u ∘ X) b (ee j))) = ε ^ 2 * ∑ i, ∑ j, (metric X b)⁻¹ i j *
        (fderiv ℝ (u ∘ X) b (ee i) * fderiv ℝ (u ∘ X) b (ee j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

end Cartan.RoundVar

namespace Cartan.RoundVar

open Cartan.Round

theorem integral_const_mul_sub_of_integral_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q J : α → ℝ} (hQ : Integrable Q μ) (hQ0 : ∫ x, Q x ∂μ = 0) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, c * (Q x - J x) ∂μ = -(c * ∫ x, J x ∂μ) := by
  by_cases hJ : Integrable J μ
  · rw [integral_const_mul, integral_sub hQ hJ, hQ0]; ring
  · have hnot : ¬Integrable (fun x => c * (Q x - J x)) μ := by
      intro h
      apply hJ
      have h2 : Integrable (fun x => Q x - J x) μ := by
        have := h.const_mul c⁻¹
        refine this.congr (Eventually.of_forall fun x => ?_)
        show c⁻¹ * (c * (Q x - J x)) = Q x - J x
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have := hQ.sub h2
      refine this.congr (Eventually.of_forall fun x => ?_)
      show Q x - (Q x - J x) = J x
      ring
    rw [integral_undef hnot, integral_undef hJ]
    ring

theorem svi_normal_point {n : ℕ} {S : Set (Space (n + 2))} (hsph : ∀ y ∈ S, ‖y‖ = 1)
    (hS : IsCompact S) (hreg : Regular n S) (hmin : Cartan.Round.Minimal n S)
    {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u)
    {ũ : Space (n + 2) → ℝ} {Ñ : Space (n + 2) → Space (n + 2)}
    (hũ : ContDiff ℝ (3 : ℕ) ũ) (hÑ : ContDiff ℝ (3 : ℕ) Ñ)
    (hũS : ∀ z ∈ S, ũ z = u z) (hÑS : ∀ z ∈ S, Ñ z = ν z) (ε : ℝ) {y : Space (n + 2)}
    (hy : y ∈ S) :
    secondVariationIntegrand S (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) y hy =
      ε ^ 2 * ((tangentialDivergence S (fun z => ũ z • gradE ũ z) y hy +
        ⟪ũ y • gradE ũ y, meanCurvature S y hy⟫_ℝ) -
          u y * jacobi (patchAt n S y).chart (patchAt n S y).base (ν y) (u ∘ (patchAt n S y).chart)) := by
  obtain ⟨hXb, D, hbD, hpar⟩ := patchAt_spec hreg hy
  have key : ∀ (z : Space (n + 2)) (hz : z ∈ S), (patchAt n S y).chart (patchAt n S y).base = z →
      secondVariationIntegrand S (fun t y => y + normalPerturbation ũ Ñ (ε * t) y) z hz =
        ε ^ 2 * ((tangentialDivergence S (fun z => ũ z • gradE ũ z) z hz +
          ⟪ũ z • gradE ũ z, meanCurvature S z hz⟫_ℝ) -
            u z * jacobi (patchAt n S y).chart (patchAt n S y).base (ν z)
              (u ∘ (patchAt n S y).chart)) := by
    rintro z hz rfl
    have hmean := hmin _ _ (chart_patchAt hpar hbD) _ (normal_at_chart hsph hν hpar hbD)
    exact svi_normal_chart hsph hS hpar hbD hz hν hu hũ hÑ hũS hÑS ε hmean
  exact key y hy hXb

theorem normal_second_variation {k : ℕ} {surface : Set (Cartan.Sphere (k + 5))}
    (hsurf : ClosedSurface (k + 4) surface) {ν : Space (k + 6) → Space (k + 6)}
    {u : Space (k + 6) → ℝ}
    (hν : UnitNormal (k + 4) (inSpace surface) ν) (hu : SmoothAlong (k + 4) (inSpace surface) u)
    (hstat : Cartan.stationary surface) :
    HasDerivAt (deriv (normalArea surface ν u)) (jacobiVariation surface ν u) 0 := by
  obtain ⟨ũ, Ñ, K, ε, hũ, hÑ, hũc, hũS, hÑS, hK, hSK, hε, hadm, hrel⟩ :=
    normal_deformation_setup hsurf hν hu
  set S := inSpace surface
  have hS : IsCompact S := inSpace_isCompact hsurf.2.1
  have hreg : Regular (k + 4) S := hsurf.2.2
  have hsph : ∀ y ∈ S, ‖y‖ = 1 := fun y hy => norm_of_mem_inSpace hy
  have hmin := minimal_of_stationary hsurf hstat
  set φ : ℝ → Space (k + 6) → Space (k + 6) := fun t y => y + normalPerturbation ũ Ñ (ε * t) y
  obtain ⟨-, hSV⟩ := second_variation_deformedArea (k + 4) 2 S univ K φ
    (isEuclidean_of_closedSurface hsurf 1 le_rfl) (hfin_of_closedSurface hsurf) hadm
  set G := normalArea surface ν u
  set c : ℝ := (hFactor (k + 4) : ℝ)
  have hc : c ≠ 0 := (hFactor_pos (k + 4)).ne'
  have hfun : (fun t => (deformedArea (k + 4) S K φ t).toReal) = fun t => c * G (ε * t) :=
    funext hrel
  rw [hfun] at hSV
  have hderiv : deriv (fun t => c * G (ε * t)) = fun t => (c * ε) * deriv G (ε * t) :=
    funext (deriv_scaled G c ε)
  rw [hderiv] at hSV
  have hmain := hasDerivAt_of_scaled (G := deriv G) (mul_ne_zero hc hε.ne') hε.ne' hSV
  convert hmain using 1
  -- the integral
  set Y : Space (k + 6) → Space (k + 6) := fun z => ũ z • gradE ũ z
  have hgr : ContDiff ℝ (2 : ℕ) (gradE ũ) := gradE_contDiff (m := 2) (by simpa using hũ)
  have hY : ContDiff ℝ 1 Y := ((hũ.of_le (by norm_num)).smul hgr).of_le (by norm_num)
  set K' := tsupport ũ ∪ S
  have hK' : IsCompact K' := hũc.union hS
  have hYK : ∀ x ∉ K', Y x = 0 := by
    intro x hx
    have : ũ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h))
    simp [Y, this]
  have hM2 := isEuclidean_of_closedSurface hsurf 2 (by norm_num)
  obtain ⟨hdivI, hHI, hdiv⟩ := submanifold_divergence_identity_compact (k + 4) (k + 6) S K' Y hM2
    hY hK'.isClosed hYK (hS.inter_right hK'.isClosed)
  set νS := Measure.comap Subtype.val (μHE[k + 4] : Measure (Space (k + 6)))
  set Qf : S → ℝ := fun y => tangentialDivergence S Y y.1 y.2 + ⟪Y y.1, meanCurvature S y.1 y.2⟫_ℝ
  have hQ : Integrable Qf νS := hdivI.add hHI
  have hQ0 : ∫ y, Qf y ∂νS = 0 := by
    simp only [Qf]
    rw [integral_add hdivI hHI, hdiv]
    ring
  set J : Space (k + 6) → ℝ := fun y =>
    u y * jacobi (patchAt (k + 4) S y).chart (patchAt (k + 4) S y).base (ν y)
      (u ∘ (patchAt (k + 4) S y).chart)
  have hpt : ∀ y : S, secondVariationIntegrand S φ y.1 y.2 = ε ^ 2 * (Qf y - J y.1) := by
    intro y
    exact svi_normal_point hsph hS hreg hmin hν hu hũ hÑ hũS hÑS ε y.2
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_const_mul_sub_of_integral_zero hQ hQ0 (pow_ne_zero 2 hε.ne')]
  have hSmeas : MeasurableSet S := hS.isClosed.measurableSet
  rw [integral_subtype_comap hSmeas J, setIntegral_muHE_eq]
  unfold jacobiVariation
  rw [← cast_dim, setIntegral_sphere_eq (k + 5) _ (by positivity) surface J]
  change -∫ y in S, J y ∂(μH[((k + 4 : ℕ) : ℝ)] : Measure (Space (k + 6))) = _
  field_simp
  ring

end Cartan.RoundVar
