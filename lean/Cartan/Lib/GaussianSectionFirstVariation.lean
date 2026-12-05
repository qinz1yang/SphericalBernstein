import Cartan.Lib.GaussianSectionDivergence

/-!
The first variation formula for the Gaussian area of a chart under a compactly supported smooth
velocity.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round

variable {d a : ℕ}

/-- The integral of a coordinate derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_first_eq_zero {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    (k : Fin d) : ∫ x, first f x k = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hcont : Continuous fun x => first f x k :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs' : HasCompactSupport fun x => first f x k := by
    apply hcs.mono'
    intro x hx
    by_contra hxs
    apply hx
    have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxs
    simp [first, hev.fderiv_eq]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
    (g := fun _ => (1 : ℝ)) (v := axis k)
    (by simpa [first] using hcont.integrable_of_hasCompactSupport hcs')
    (by simp) (by simpa using hf.continuous.integrable_of_hasCompactSupport hcs)
    (fun x _ => hd x) (fun x _ => differentiableAt_const _)
  have h0 : ∀ x, fderiv ℝ (fun _ : Space d => (1 : ℝ)) x = 0 := fun x => fderiv_const_apply _
  simp only [h0, ContinuousLinearMap.zero_apply, mul_zero, integral_zero, mul_one] at h
  have e : ∫ x, first f x k = ∫ x, fderiv ℝ f x (axis k) := rfl
  linarith

theorem tangentCoeffs_zero (chart : Space d → Space a) (u : Space d) :
    tangentCoeffs chart u 0 = 0 := by
  simp only [tangentCoeffs, inner_zero_right]
  exact Matrix.mulVec_zero _

theorem normalPart_zero (chart : Space d → Space a) (u : Space d) : normalPart chart u 0 = 0 := by
  simp [normalPart, tangentPart, tangentCoeffs_zero]

theorem mean_zero_normal (chart : Space d → Space a) (u : Space d) : mean chart u 0 = 0 := by
  have h : secondForm chart u 0 = 0 := by ext i j; simp [secondForm]
  simp [mean, shape, h]

/-- The Gaussian first variation formula. -/
theorem hasDerivAt_gaussian_first_variation {chart velocity : Space d → Space a}
    {domain : Set (Space d)} (hopen : IsOpen domain) (hchart : ContDiffOn ℝ ∞ chart domain)
    (hinj : ∀ base ∈ domain, Function.Injective (fderiv ℝ chart base))
    (hvel : ContDiff ℝ ∞ velocity) (hcpt : HasCompactSupport velocity)
    (hsupp : tsupport velocity ⊆ domain) :
    HasDerivAt (fun time : ℝ => ∫ base in domain,
        gaussDensity (fun coord => chart coord + time • velocity coord) base - gaussDensity chart base)
      (-∫ base in domain, gaussDensity chart base *
        (mean chart base (normalPart chart base (velocity base)) +
          ⟪chart base, normalPart chart base (velocity base)⟫_ℝ)) 0 := by
  set K := tsupport velocity with hKdef
  have hK : IsCompact K := hcpt
  have hc2 : ∀ b ∈ domain, ContDiffAt ℝ 2 chart b := fun b hb =>
    (hchart.contDiffAt (hopen.mem_nhds hb)).of_le (by simp)
  have hdetpos : ∀ b ∈ domain, 0 < (metric chart b).det := fun b hb =>
    Cartan.Angular.metric_det_pos (hinj b hb)
  have hdetev : ∀ b ∈ domain, ∀ᶠ c in 𝓝 b, 0 < (metric chart c).det := fun b hb =>
    Filter.eventually_of_mem (hopen.mem_nhds hb) fun c hc => hdetpos c hc
  have hv2 : ∀ b, ContDiffAt ℝ 2 velocity b := fun b => hvel.contDiffAt.of_le (by simp)
  have hv1 : ∀ b, ContDiffAt ℝ 1 velocity b := fun b => hvel.contDiffAt.of_le (by simp)
  have hcd : ∀ b ∈ domain, DifferentiableAt ℝ chart b := fun b hb =>
    (hc2 b hb).differentiableAt (by simp)
  have hvd : ∀ b, DifferentiableAt ℝ velocity b := fun b => (hv2 b).differentiableAt (by simp)
  have hzero : ∀ b ∉ K, velocity =ᶠ[𝓝 b] 0 := fun b hb => notMem_tsupport_iff_eventuallyEq.mp hb
  set F : ℝ × Space d → ℝ := fun p =>
    gaussDensity (fun coord => chart coord + p.1 • velocity coord) p.2 - gaussDensity chart p.2 with hF
  -- the integrand vanishes off the support
  have hFout : ∀ t, ∀ b ∉ K, F (t, b) = 0 := by
    intro t b hb
    have hev : (fun coord => chart coord + t • velocity coord) =ᶠ[𝓝 b] chart := by
      filter_upwards [hzero b hb] with c hc; simp [hc]
    have hfd : fderiv ℝ (fun coord => chart coord + t • velocity coord) b = fderiv ℝ chart b :=
      hev.fderiv_eq
    have hval : chart b + t • velocity b = chart b := hev.self_of_nhds
    have hm : metric (fun coord => chart coord + t • velocity coord) b = metric chart b := by
      ext i j; simp only [metric, first, hfd]
    simp only [hF, gaussDensity, Cartan.Axial.areaElement, hm, hval, sub_self]
  have hint : ∀ t, ∫ b in domain, F (t, b) = ∫ b in K, F (t, b) := fun t =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet hsupp
      (fun b hb => hFout t b hb.2)
  -- the integrand as a joint function
  have hFeq : ∀ p : ℝ × Space d, p.2 ∈ domain →
      F p = jointDensity chart velocity p - jointDensity chart velocity (0, p.2) := by
    intro p hp
    simp only [hF]
    rw [gaussDensity_add_smul p.1 (hcd p.2 hp) (hvd p.2), jointDensity_zero]
  have hFC1 : ∀ u ∈ domain, ContDiffAt ℝ 1 F (0, u) := by
    intro u hu
    have hJ := contDiffAt_jointDensity (t := 0) (hc2 u hu) (hv2 u)
      (by rw [jointMetric_zero]; exact hdetpos u hu)
    have hG : ContDiffAt ℝ 1 (fun p : ℝ × Space d => gaussDensity chart p.2) (0, u) :=
      (contDiffAt_gaussDensity (m := 1) ((hc2 u hu).of_le (by norm_num)) (hdetpos u hu)).comp
        (0, u) contDiffAt_snd
    have hJ0 : ContDiffAt ℝ 1 (fun p : ℝ × Space d => jointDensity chart velocity (0, p.2)) (0, u) := by
      simpa [jointDensity_zero] using hG
    apply (hJ.sub hJ0).congr_of_eventuallyEq
    have hmem : ∀ᶠ p : ℝ × Space d in 𝓝 (0, u), p.2 ∈ domain :=
      continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu)
    filter_upwards [hmem] with p hp
    exact hFeq p hp
  have hder := hasDerivAt_setIntegral_of_contDiffAt (μ := (volume : Measure (Space d))) hK
    fun u hu => hFC1 u (hsupp hu)
  -- the time derivative pointwise
  set I : Space d → ℝ := fun u => gaussDensity chart u * (∑ i, ∑ j, (metric chart u)⁻¹ i j *
    ⟪first chart u i, first velocity u j⟫_ℝ - ⟪chart u, velocity u⟫_ℝ) with hI
  have hamp : ∀ u ∈ domain, Cartan.Variation.amplitudeDerivative F (0, u) = I u := by
    intro u hu
    have h1 := Cartan.Variation.hasDerivAt_amplitudeSlice (field := F) (point := (0, u))
      ((hFC1 u hu).differentiableAt (by simp))
    have h2 := (hasDerivAt_jointDensity_time chart velocity (hdetpos u hu)).sub_const
      (jointDensity chart velocity (0, u))
    apply h1.unique
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact hFeq (t, u) hu
  -- the flux functions
  set flux : Fin d → Space d → ℝ := fun k b =>
    gaussDensity chart b * tangentCoeffs chart b (velocity b) k with hflux
  have hfluxzero : ∀ k, ∀ b ∉ K, flux k =ᶠ[𝓝 b] 0 := by
    intro k b hb
    filter_upwards [hzero b hb] with c hc
    have hc' : velocity c = 0 := hc
    simp only [hflux, hc', tangentCoeffs, inner_zero_right, Pi.zero_apply]
    rw [show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero]
    simp
  have hfluxC : ∀ k, ContDiff ℝ 1 (flux k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro b
    by_cases hb : b ∈ domain
    · exact (contDiffAt_gaussDensity (m := 1) ((hc2 b hb).of_le (by norm_num)) (hdetpos b hb)).mul
        (contDiffAt_tangentCoeffs (m := 1) ((hc2 b hb).of_le (by norm_num)) (hv1 b) (hdetpos b hb) k)
    · have hbK : b ∉ K := fun h => hb (hsupp h)
      exact contDiffAt_const.congr_of_eventuallyEq (hfluxzero k b hbK)
  have hfluxcs : ∀ k, HasCompactSupport (flux k) := by
    intro k
    apply hcpt.mono'
    intro b hb
    by_contra hbK
    exact hb (hfluxzero k b hbK).self_of_nhds
  have hdiv : ∀ u ∈ domain, I u = ∑ k, first (flux k) u k -
      gaussDensity chart u * (mean chart u (normalPart chart u (velocity u)) +
        ⟪chart u, normalPart chart u (velocity u)⟫_ℝ) := fun u hu =>
    divergence_identity (hc2 u hu) (hdetev u hu) (hv1 u)
  set P : Space d → ℝ := fun u => gaussDensity chart u *
    (mean chart u (normalPart chart u (velocity u)) + ⟪chart u, normalPart chart u (velocity u)⟫_ℝ)
    with hP
  set D : Space d → ℝ := fun u => ∑ k, first (flux k) u k with hD
  have hDcont : Continuous D := continuous_finset_sum _ fun k _ =>
    ((hfluxC k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDout : ∀ u ∉ K, D u = 0 := by
    intro u hu
    simp only [hD]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [first, (hfluxzero k u hu).fderiv_eq]
  have hDint : ∫ u in K, D u = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hDout, hD]
    rw [integral_finset_sum]
    · exact Finset.sum_eq_zero fun k _ => integral_first_eq_zero (hfluxC k) (hfluxcs k) k
    · intro k _
      exact (((hfluxC k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (by
          apply (hfluxcs k).mono'
          intro b hb
          by_contra hbK
          apply hb
          simp [first, (notMem_tsupport_iff_eventuallyEq.mp hbK).fderiv_eq])
  have hampcont : ContinuousOn (fun u => Cartan.Variation.amplitudeDerivative F (0, u)) K := by
    intro u hu
    have := (Cartan.Variation.contDiffAt_amplitudeDerivative (order := 0)
      (by simpa using hFC1 u (hsupp hu))).continuousAt
    exact (this.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hPout : ∀ u ∉ K, P u = 0 := by
    intro u hu
    have : velocity u = 0 := by simpa using (hzero u hu).self_of_nhds
    simp only [hP, this, normalPart_zero, mean_zero_normal, inner_zero_right, add_zero, mul_zero]
  have hPK : ∫ u in K, P u = ∫ u in domain, P u :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet hsupp
      (fun b hb => hPout b hb.2)).symm
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hampK : ∫ u in K, Cartan.Variation.amplitudeDerivative F (0, u) = ∫ u in K, (D u - P u) :=
    setIntegral_congr_fun hKm fun u hu => by rw [hamp u (hsupp hu), hdiv u (hsupp hu)]
  have hDiK : IntegrableOn D K := hDcont.continuousOn.integrableOn_compact hK
  have hPiK : IntegrableOn P K := by
    have : IntegrableOn (fun u => D u - Cartan.Variation.amplitudeDerivative F (0, u)) K :=
      hDiK.sub (hampcont.integrableOn_compact hK)
    refine this.congr_fun (fun u hu => ?_) hKm
    simp only
    rw [hamp u (hsupp hu), hdiv u (hsupp hu)]
    simp only [hD, hP]
    ring
  have hvalue : ∫ u in K, Cartan.Variation.amplitudeDerivative F (0, u) = -∫ u in domain, P u := by
    rw [hampK, integral_sub hDiK hPiK, hDint, hPK]; ring
  rw [hvalue] at hder
  have hfun : (fun time : ℝ => ∫ base in domain,
      gaussDensity (fun coord => chart coord + time • velocity coord) base - gaussDensity chart base) =
      fun t => ∫ u in K, F (t, u) := by
    funext t; exact hint t
  rw [hfun]
  exact hder

end Cartan.GaussianSection
