import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift
import Cartan.Spec.axial_affine_gaussian_force_criterion
import Cartan.Lib.GaussianSectionIdentity
import Cartan.Lib.GaussianSectionFirstVariation

/-!
Compactly supported Gaussian first variations of the affine section vanish exactly when the
zero-scale force vanishes on the positive hemisphere.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Proof.AxialAffineGaussian

open Cartan.Round Cartan.GaussianSection Cartan.NormalTube

theorem patchAt_at {dim amb : ℕ} {S : Set (Space amb)} {x : Space amb}
    (h : ∃ patch : Patch dim amb, patch.At S x) : (patchAt dim S x).At S x := by
  unfold patchAt
  rw [dif_pos h]
  exact h.choose_spec

theorem tangentCoeffs_smul {d a : ℕ} (chart : Space d → Space a) (u : Space d) (c : ℝ)
    (w : Space a) : tangentCoeffs chart u (c • w) = c • tangentCoeffs chart u w := by
  have : (fun col => ⟪first chart u col, c • w⟫_ℝ) = c • fun col => ⟪first chart u col, w⟫_ℝ := by
    funext col; simp [inner_smul_right]
  simp only [tangentCoeffs, this, Matrix.mulVec_smul]

theorem normalPart_smul {d a : ℕ} (chart : Space d → Space a) (u : Space d) (c : ℝ)
    (w : Space a) : normalPart chart u (c • w) = c • normalPart chart u w := by
  simp only [normalPart, tangentPart, tangentCoeffs_smul, Pi.smul_apply, smul_eq_mul, smul_sub,
    Finset.smul_sum, smul_smul]

theorem tangentCoeffs_of_normal {d a : ℕ} (chart : Space d → Space a) (u : Space d) (w : Space a)
    (hw : ∀ i, ⟪first chart u i, w⟫_ℝ = 0) : tangentCoeffs chart u w = 0 := by
  have : (fun col => ⟪first chart u col, w⟫_ℝ) = 0 := funext hw
  simp only [tangentCoeffs, this, Matrix.mulVec_zero]

theorem normalPart_of_normal {d a : ℕ} (chart : Space d → Space a) (u : Space d) (w : Space a)
    (hw : ∀ i, ⟪first chart u i, w⟫_ℝ = 0) : normalPart chart u w = w := by
  simp [normalPart, tangentPart, tangentCoeffs_of_normal chart u w hw]

theorem gaussDensity_nonneg {d a : ℕ} (chart : Space d → Space a) (u : Space d) :
    0 ≤ gaussDensity chart u :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem gaussDensity_pos {d a : ℕ} {chart : Space d → Space a} {u : Space d}
    (hdet : 0 < (metric chart u).det) : 0 < gaussDensity chart u :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hdet)

/-- The balance of the normal part of a fixed vector is continuous where the chart is smooth. -/
theorem continuousAt_balance {d a : ℕ} {chart : Space d → Space a} {u : Space d}
    (hc : ContDiffAt ℝ 2 chart u) (hdet : 0 < (metric chart u).det) (w : Space a) :
    ContinuousAt (fun b => mean chart b (normalPart chart b w) +
      ⟪chart b, normalPart chart b w⟫_ℝ) u := by
  have hc1 : ContDiffAt ℝ ((1 : ℕ) + 1) chart u := hc.of_le (by norm_num)
  have hc0 : ContDiffAt ℝ ((0 : ℕ) + 1) chart u := hc.of_le (by norm_num)
  have hfirst : ∀ k, ContDiffAt ℝ 0 (fun b => first chart b k) u := fun k =>
    contDiffAt_first (m := 0) hc0 k
  have hsecond : ∀ i j, ContDiffAt ℝ 0 (fun b => second chart b i j) u := fun i j =>
    contDiffAt_first (m := 0) (by simpa using contDiffAt_first (m := 1) hc1 j) i
  have hcoef : ∀ k, ContDiffAt ℝ 0 (fun b => tangentCoeffs chart b w k) u := fun k =>
    contDiffAt_tangentCoeffs (m := 0) (velocity := fun _ => w) hc0 contDiffAt_const hdet k
  have hNP : ContDiffAt ℝ 0 (fun b => normalPart chart b w) u := by
    simp only [normalPart, tangentPart]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ => (hcoef k).smul (hfirst k))
  have hG : ∀ i j, ContDiffAt ℝ 0 (fun b => (metric chart b)⁻¹ i j) u := fun i j =>
    contDiffAt_metric_inv_entry (m := 0) hc0 hdet i j
  have hY : ContDiffAt ℝ 0 chart u := hc.of_le (by norm_num)
  simp only [mean_eq_sum]
  exact ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hG i j).mul ((hsecond j i).inner ℝ hNP)).add (hY.inner ℝ hNP)).continuousAt

end Cartan.Proof.AxialAffineGaussian

namespace Cartan.Proof

open Cartan.Round Cartan.GaussianSection Cartan.NormalTube Cartan.Proof.AxialAffineGaussian

theorem axial_affine_gaussian_force_criterion : Cartan.Spec.axial_affine_gaussian_force_criterion := by
  intro surface normal hreg hunit
  have hsph : ∀ p ∈ inSpace surface, ‖p‖ = 1 := by
    rintro _ ⟨q, _, rfl⟩; simpa using q.2
  have hNC : ∀ X D, ParametrizesOn (inSpace surface) X D → IsNormalChart (inSpace surface) normal X D :=
    fun X D hX => ⟨hX, hsph, hunit⟩
  -- the selected patch at a positive point and its Gaussian chart
  have hsel : ∀ p ∈ Cartan.Axial.positivePart surface,
      ∃ D, (patchAt 5 (inSpace surface) p).base ∈ D ∧
        ParametrizesOn (inSpace surface) (patchAt 5 (inSpace surface) p).chart D ∧
        (patchAt 5 (inSpace surface) p).chart (patchAt 5 (inSpace surface) p).base = p := by
    intro p hp
    obtain ⟨hpt, D, hbD, hD⟩ := patchAt_at (hreg p hp.1)
    exact ⟨D, hbD, hD, hpt⟩
  constructor
  · -- stationarity gives vanishing force
    rintro ⟨-, hstat⟩ p hp
    obtain ⟨D, hbD, hD, hpt⟩ := hsel p hp
    set P := patchAt 5 (inSpace surface) p with hPdef
    set X := P.chart
    set u0 := P.base
    have hNCX := hNC X D hD
    set D1 := D ∩ X ⁻¹' {q | 0 < axial q}
    have hY1 := gaussChart_parametrizes hD
    have hy0 : 0 < axial (X u0) := by rw [hpt]; exact hp.2
    have hu0 : u0 ∈ D1 := ⟨hbD, hy0⟩
    set Y := gaussMap ∘ X
    set w0 := horizontal (normal (X u0))
    set Q : Space 5 → ℝ := fun b => mean Y b (normalPart Y b w0) + ⟪Y b, normalPart Y b w0⟫_ℝ
    have hforce : Cartan.Axial.force 0 surface normal p = Cartan.Axial.forceAt 0 ⟨X, u0⟩ (normal (X u0)) := by
      simp only [Cartan.Axial.force, ← hPdef]
      rw [hpt]
    rw [hforce]
    by_contra hF
    have hQ0 : Q u0 = axial (X u0) / Real.sqrt 3 * Cartan.Axial.forceAt 0 ⟨X, u0⟩ (normal (X u0)) := by
      simp only [Q]
      rw [normalPart_of_normal Y u0 w0 (inner_first_gaussChart_N hNCX hbD hy0)]
      exact gauss_balance hNCX hbD hy0
    have hQ0ne : Q u0 ≠ 0 := by
      rw [hQ0]; exact mul_ne_zero (div_pos hy0 sqrt3_pos).ne' hF
    -- smoothness facts on D1
    have hD1open : IsOpen D1 := hY1.1
    have hYc : ∀ b ∈ D1, ContDiffAt ℝ 2 Y b := fun b hb =>
      (hY1.2.1.contDiffAt (hD1open.mem_nhds hb)).of_le (by simp)
    have hdet : ∀ b ∈ D1, 0 < (metric Y b).det := fun b hb =>
      Cartan.Angular.metric_det_pos (hY1.2.2.1 b hb)
    have hQc : ∀ b ∈ D1, ContinuousAt Q b := fun b hb => continuousAt_balance (hYc b hb) (hdet b hb) w0
    have hρc : ∀ b ∈ D1, ContinuousAt (gaussDensity Y) b := fun b hb =>
      (contDiffAt_gaussDensity (m := 0) ((hYc b hb).of_le (by norm_num)) (hdet b hb)).continuousAt
    -- a ball where the balance keeps its sign
    have hev : ∀ᶠ b in 𝓝 u0, b ∈ D1 ∧ 0 < Q b * Q u0 := by
      refine (hD1open.eventually_mem hu0).and ?_
      have hcont : ContinuousAt (fun b => Q b * Q u0) u0 := (hQc u0 hu0).mul continuousAt_const
      exact continuousAt_const.eventually_lt hcont (mul_self_pos.mpr hQ0ne)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
    let f : ContDiffBump u0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    set V : Space 5 → Space 6 := fun b => f b • w0 with hV
    have hVc : ContDiff ℝ ∞ V := (f.contDiff (n := ⊤)).smul contDiff_const
    have hVcs : HasCompactSupport V := f.hasCompactSupport.smul_right
    have htsf : tsupport f ⊆ Metric.ball u0 ε := by
      rw [f.tsupport_eq]
      exact Metric.closedBall_subset_ball (by simp [f]; linarith)
    have htsV : tsupport V ⊆ tsupport f := tsupport_smul_subset_left _ _
    have hVsupp : tsupport V ⊆ D1 := fun b hb => (hball (htsf (htsV hb))).1
    have hder1 := hstat Y D1 hY1 V hVc hVcs hVsupp
    have hder2 := hasDerivAt_gaussian_first_variation hY1.1 hY1.2.1 hY1.2.2.1 hVc hVcs hVsupp
    have hzero := hder2.unique hder1
    -- the integrand
    have hint : ∀ b, gaussDensity Y b * (mean Y b (normalPart Y b (V b)) + ⟪Y b, normalPart Y b (V b)⟫_ℝ) =
        gaussDensity Y b * f b * Q b := by
      intro b
      simp only [hV, normalPart_smul, mean_smul_normal, inner_smul_right, Q]
      ring
    simp only [hint] at hzero
    set h : Space 5 → ℝ := fun b => gaussDensity Y b * f b * Q b * Q u0
    have hfz : ∀ b ∉ Metric.ball u0 ε, f b = 0 := fun b hb =>
      image_eq_zero_of_notMem_tsupport (f := (f : Space 5 → ℝ)) fun h' => hb (htsf h')
    have hhc : Continuous h := by
      rw [continuous_iff_continuousAt]
      intro b
      by_cases hb : b ∈ D1
      · exact (((hρc b hb).mul f.continuous.continuousAt).mul (hQc b hb)).mul continuousAt_const
      · have : b ∉ tsupport f := fun h' => hb (hball (htsf h')).1
        have hev0 : (f : Space 5 → ℝ) =ᶠ[𝓝 b] 0 := notMem_tsupport_iff_eventuallyEq.mp this
        apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [hev0] with c hc
        simp only [h, hc, Pi.zero_apply, mul_zero, zero_mul]
    have hhcs : HasCompactSupport h := by
      apply f.hasCompactSupport.mono'
      intro b hb
      by_contra hbs
      apply hb
      simp only [h, image_eq_zero_of_notMem_tsupport (f := (f : Space 5 → ℝ)) hbs, mul_zero, zero_mul]
    have hhnn : 0 ≤ h := by
      intro b
      by_cases hb : b ∈ Metric.ball u0 ε
      · have := (hball hb).2
        have h1 := gaussDensity_nonneg Y b
        have h2 : 0 ≤ f b := f.nonneg
        simp only [h, Pi.zero_apply]
        rw [mul_assoc]
        exact mul_nonneg (mul_nonneg h1 h2) this.le
      · simp [h, hfz b hb]
    have hh0 : h u0 ≠ 0 := by
      have hf1 : f u0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [f]; linarith))
      simp only [h, hf1, mul_one]
      exact mul_ne_zero (mul_ne_zero (gaussDensity_pos (hdet u0 hu0)).ne' hQ0ne) hQ0ne
    have hpos := hhc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hhcs hhnn hh0
    have hset : ∫ b in D1, gaussDensity Y b * f b * Q b = ∫ b, gaussDensity Y b * f b * Q b := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro b hb
      have : b ∉ Metric.ball u0 ε := fun h' => hb (hball h').1
      simp [hfz b this]
    have : ∫ b, h b = (∫ b, gaussDensity Y b * f b * Q b) * Q u0 := integral_mul_const _ _
    rw [this, ← hset] at hpos
    have hI : (∫ b in D1, gaussDensity Y b * f b * Q b) = 0 := by linarith
    rw [hI, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · -- vanishing force gives stationarity
    intro hforce
    refine ⟨regular_gaussianImage hreg, ?_⟩
    intro chart domain hpar velocity hvel hcpt hsupp
    have hGV := hasDerivAt_gaussian_first_variation hpar.1 hpar.2.1 hpar.2.2.1 hvel hcpt hsupp
    have hzero : ∀ u ∈ domain, mean chart u (normalPart chart u (velocity u)) +
        ⟪chart u, normalPart chart u (velocity u)⟫_ℝ = 0 := by
      intro u hu
      set w := normalPart chart u (velocity u)
      have hdetu : 0 < (metric chart u).det := Cartan.Angular.metric_det_pos (hpar.2.2.1 u hu)
      have hw2 : ∀ k, ⟪first chart u k, w⟫_ℝ = 0 := fun k =>
        inner_first_normalPart chart u hdetu (velocity u) k
      -- the point lies in the Gaussian image
      have hmem : chart u ∈ Cartan.Axial.gaussianImage surface := by
        obtain ⟨-, -, -, -, O, -, himg⟩ := hpar
        have : chart u ∈ chart '' domain := mem_image_of_mem chart hu
        rw [himg] at this; exact this.1
      obtain ⟨p, hp, hpu⟩ := hmem
      obtain ⟨D, hbD, hD, hpt⟩ := hsel p hp
      set P := patchAt 5 (inSpace surface) p with hPdef
      set X := P.chart
      set u0 := P.base
      have hNCX := hNC X D hD
      have hY1 := gaussChart_parametrizes hD
      have hy0 : 0 < axial (X u0) := by rw [hpt]; exact hp.2
      have hu0 : u0 ∈ D ∩ X ⁻¹' {q | 0 < axial q} := ⟨hbD, hy0⟩
      have heq : (gaussMap ∘ X) u0 = chart u := by
        simp only [Function.comp_apply, hpt]; exact hpu
      obtain ⟨φ, hφ, hφu, hev⟩ := exists_transition hY1 hpar hu0 hu heq
      have hφ2 : ContDiffAt ℝ 2 φ u := hφ.of_le (by simp)
      have hY2 : ContDiffAt ℝ 2 (gaussMap ∘ X) (φ u) := by
        rw [hφu]; exact (contDiffAt_gaussChart hNCX hbD hy0).of_le (by simp)
      have hw1 : ∀ i, ⟪first (gaussMap ∘ X) u0 i, w⟫_ℝ = 0 := by
        intro i
        have := normal_of_transition hφ2 hY2 hev (hpar.2.2.1 u hu) hw2 i
        rwa [hφu] at this
      have hmean := mean_of_transition hφ2 hY2 hev (hpar.2.2.1 u hu)
        (by rw [hφu]; exact hw1)
      rw [hmean, hφu, ← heq]
      obtain ⟨β, hβ⟩ := gauss_balance_normal hNCX hbD hy0 hw1
      rw [hβ]
      have hF := hforce p hp
      simp only [Cartan.Axial.force, ← hPdef] at hF
      have hP : (⟨X, u0⟩ : Patch 5 7) = P := rfl
      have hXu : X u0 = p := hpt
      rw [hP, hXu, hF, mul_zero]
    have hval : (-∫ base in domain, gaussDensity chart base *
        (mean chart base (normalPart chart base (velocity base)) +
          ⟪chart base, normalPart chart base (velocity base)⟫_ℝ)) = 0 := by
      rw [neg_eq_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      rw [hzero u hu, mul_zero]
    rw [hval] at hGV
    exact hGV

end Cartan.Proof
