import Cartan.Lib.ReflectedAxialLift
import Cartan.Lib.CompactParameterHessian
import Cartan.Lib.NormalGraphJets
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.GaussianSectionJacobi

/-!
The first variation of the Gaussian area of a chart: for a compactly supported smooth velocity,
the derivative at time zero of the Gaussian area is minus the integral of the Gaussian density
times `mean (V⊥) + ⟪Y, V⊥⟫`, where `V⊥` is the part of the velocity normal to the chart.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round

variable {d a : ℕ}

/-- The Gaussian density of a chart. -/
def gaussDensity (chart : Space d → Space a) (base : Space d) : ℝ :=
  Real.exp (-‖chart base‖ ^ 2 / 2) * Cartan.Axial.areaElement chart base

/-- The part of a vector normal to the chart. -/
def normalPart (chart : Space d → Space a) (base : Space d) (w : Space a) : Space a :=
  w - tangentPart chart base w

theorem hasDerivAt_det_real {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Fin n → Fin n → ℝ}
    {x : ℝ} (hM : ∀ i j, HasDerivAt (fun y => M y i j) (M' i j) x) (hdet : IsUnit (M x).det) :
    HasDerivAt (fun y => (M y).det) ((M x).det * ∑ i, ∑ j, (M x)⁻¹ j i * M' i j) x := by
  have h := (hasFDerivAt_det (fun i j => (hM i j).hasFDerivAt) hdet).hasDerivAt
  convert h using 1
  simp [Finset.mul_sum]

theorem first_add_smul {chart velocity : Space d → Space a} {u : Space d} (t : ℝ)
    (hc : DifferentiableAt ℝ chart u) (hv : DifferentiableAt ℝ velocity u) (i : Fin d) :
    first (fun c => chart c + t • velocity c) u i = first chart u i + t • first velocity u i := by
  have h : HasFDerivAt (fun c => chart c + t • velocity c)
      (fderiv ℝ chart u + t • fderiv ℝ velocity u) u :=
    hc.hasFDerivAt.add (hv.hasFDerivAt.const_smul t)
  unfold first
  rw [h.fderiv]
  simp

/-- The metric of `chart + t • velocity` as a joint function of `(t, u)`. -/
def jointMetric (chart velocity : Space d → Space a) (p : ℝ × Space d) : Square d :=
  Matrix.of fun i j => ⟪first chart p.2 i + p.1 • first velocity p.2 i,
    first chart p.2 j + p.1 • first velocity p.2 j⟫_ℝ

def jointDensity (chart velocity : Space d → Space a) (p : ℝ × Space d) : ℝ :=
  Real.exp (-‖chart p.2 + p.1 • velocity p.2‖ ^ 2 / 2) * Real.sqrt (jointMetric chart velocity p).det

theorem metric_add_smul {chart velocity : Space d → Space a} {u : Space d} (t : ℝ)
    (hc : DifferentiableAt ℝ chart u) (hv : DifferentiableAt ℝ velocity u) :
    metric (fun c => chart c + t • velocity c) u = jointMetric chart velocity (t, u) := by
  ext i j
  simp [metric, jointMetric, first_add_smul t hc hv]

theorem gaussDensity_add_smul {chart velocity : Space d → Space a} {u : Space d} (t : ℝ)
    (hc : DifferentiableAt ℝ chart u) (hv : DifferentiableAt ℝ velocity u) :
    gaussDensity (fun c => chart c + t • velocity c) u = jointDensity chart velocity (t, u) := by
  simp [gaussDensity, jointDensity, Cartan.Axial.areaElement, metric_add_smul t hc hv]

theorem jointMetric_zero (chart velocity : Space d → Space a) (u : Space d) :
    jointMetric chart velocity (0, u) = metric chart u := by
  ext i j; simp [jointMetric, metric]

theorem jointDensity_zero (chart velocity : Space d → Space a) (u : Space d) :
    jointDensity chart velocity (0, u) = gaussDensity chart u := by
  simp [jointDensity, gaussDensity, Cartan.Axial.areaElement, jointMetric_zero]

theorem contDiffAt_first_snd {chart : Space d → Space a} {u : Space d} {t : ℝ}
    (hc : ContDiffAt ℝ 2 chart u) (i : Fin d) :
    ContDiffAt ℝ 1 (fun p : ℝ × Space d => first chart p.2 i) (t, u) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ chart) u := hc.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun b => first chart b i) u := h1.clm_apply contDiffAt_const
  exact h2.comp (t, u) contDiffAt_snd

theorem contDiffAt_jointMetric_entry {chart velocity : Space d → Space a} {u : Space d} {t : ℝ}
    (hc : ContDiffAt ℝ 2 chart u) (hv : ContDiffAt ℝ 2 velocity u) (i j : Fin d) :
    ContDiffAt ℝ 1 (fun p => jointMetric chart velocity p i j) (t, u) := by
  simp only [jointMetric, Matrix.of_apply]
  exact ((contDiffAt_first_snd hc i).add (contDiffAt_fst.smul (contDiffAt_first_snd hv i))).inner ℝ
    ((contDiffAt_first_snd hc j).add (contDiffAt_fst.smul (contDiffAt_first_snd hv j)))

theorem contDiffAt_jointDensity {chart velocity : Space d → Space a} {u : Space d} {t : ℝ}
    (hc : ContDiffAt ℝ 2 chart u) (hv : ContDiffAt ℝ 2 velocity u)
    (hpos : 0 < (jointMetric chart velocity (t, u)).det) :
    ContDiffAt ℝ 1 (jointDensity chart velocity) (t, u) := by
  have hdet : ContDiffAt ℝ 1 (fun p => (jointMetric chart velocity p).det) (t, u) :=
    Cartan.Angular.contDiffAt_coordinateDet fun i j => contDiffAt_jointMetric_entry hc hv i j
  have hpt : ContDiffAt ℝ 1 (fun p : ℝ × Space d => chart p.2 + p.1 • velocity p.2) (t, u) :=
    ((hc.of_le (by norm_num)).comp (t, u) contDiffAt_snd).add
      (contDiffAt_fst.smul ((hv.of_le (by norm_num)).comp (t, u) contDiffAt_snd))
  unfold jointDensity
  exact ((hpt.norm_sq ℝ).neg.div_const 2).exp.mul (hdet.sqrt hpos.ne')


theorem sum_inv_symm_inner' (chart : Space d → Space a) (u : Space d) (w : Fin d → Space a) :
    ∑ i, ∑ j, (metric chart u)⁻¹ j i * (⟪w i, first chart u j⟫_ℝ + ⟪first chart u i, w j⟫_ℝ) =
      2 * ∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪first chart u i, w j⟫_ℝ := by
  have h1 : ∑ i, ∑ j, (metric chart u)⁻¹ j i * ⟪w i, first chart u j⟫_ℝ =
      ∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪first chart u i, w j⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have h2 : ∑ i, ∑ j, (metric chart u)⁻¹ j i * ⟪first chart u i, w j⟫_ℝ =
      ∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪first chart u i, w j⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Cartan.NormalTube.metric_inv_symm]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]; ring

theorem sum_inv_symm_inner (chart velocity : Space d → Space a) (u : Space d) :
    ∑ i, ∑ j, (metric chart u)⁻¹ j i *
        (⟪first velocity u i, first chart u j⟫_ℝ + ⟪first chart u i, first velocity u j⟫_ℝ) =
      2 * ∑ i, ∑ j, (metric chart u)⁻¹ i j * ⟪first chart u i, first velocity u j⟫_ℝ :=
  sum_inv_symm_inner' chart u (fun i => first velocity u i)

/-- The time derivative at zero of the joint density. -/
theorem hasDerivAt_jointDensity_time (chart velocity : Space d → Space a) {u : Space d}
    (hdet : 0 < (metric chart u).det) :
    HasDerivAt (fun t => jointDensity chart velocity (t, u))
      (gaussDensity chart u * (∑ i, ∑ j, (metric chart u)⁻¹ i j *
        ⟪first chart u i, first velocity u j⟫_ℝ - ⟪chart u, velocity u⟫_ℝ)) 0 := by
  have hlin (p q : Space a) : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have hent : ∀ i j, HasDerivAt (fun t => jointMetric chart velocity (t, u) i j)
      (⟪first velocity u i, first chart u j⟫_ℝ + ⟪first chart u i, first velocity u j⟫_ℝ) 0 := by
    intro i j
    have := (hlin (first chart u i) (first velocity u i)).inner ℝ
      (hlin (first chart u j) (first velocity u j))
    simp only [jointMetric, Matrix.of_apply]
    convert this using 1
    simp only [zero_smul, add_zero]
    ring
  have hdetu : IsUnit (jointMetric chart velocity (0, u)).det := by
    rw [jointMetric_zero]; exact isUnit_iff_ne_zero.mpr hdet.ne'
  have hD := hasDerivAt_det_real hent hdetu
  rw [jointMetric_zero] at hD
  have hS := hD.sqrt (by rw [jointMetric_zero]; exact hdet.ne')
  have hE := (((hlin (chart u) (velocity u)).norm_sq).neg.div_const 2).exp
  have hP := hE.mul hS
  have key : ∀ (E D S c r : ℝ), r ≠ 0 → D = r * r →
      E * r * (S - c) = E * (-(2 * c) / 2) * r + E * (D * (2 * S) / (2 * r)) := by
    intro E D S c r hr hD
    subst hD
    field_simp
    ring
  simp only [jointDensity]
  convert hP using 1
  rw [jointMetric_zero, sum_inv_symm_inner]
  simp only [Pi.neg_apply, zero_smul, add_zero, gaussDensity, Cartan.Axial.areaElement]
  exact key _ _ _ _ _ (Real.sqrt_pos.mpr hdet).ne' (Real.mul_self_sqrt hdet.le).symm

/-- Differentiation under a compact set integral of a function that is `C¹` near time zero. -/
theorem hasDerivAt_setIntegral_of_contDiffAt {Base : Type*} [NormedAddCommGroup Base]
    [NormedSpace ℝ Base] [MeasurableSpace Base] [BorelSpace Base] {μ : Measure Base}
    [IsFiniteMeasureOnCompacts μ] {K : Set Base} (hK : IsCompact K) {F : ℝ × Base → ℝ}
    (hF : ∀ u ∈ K, ContDiffAt ℝ 1 F (0, u)) :
    HasDerivAt (fun t => ∫ u in K, F (t, u) ∂μ)
      (∫ u in K, Cartan.Variation.amplitudeDerivative F (0, u) ∂μ) 0 := by
  let good := {p : ℝ × Base | ContDiffAt ℝ 1 F p}
  have hgood : good ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall fun p hp => by
    rw [← nhds_prod_eq]
    exact (hF p hp).eventually (by simp)
  obtain ⟨around, haround, region, hregion, hsub⟩ := Filter.mem_prod_iff.mp hgood
  obtain ⟨times, ⟨ht0, ht⟩, htinc⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp haround
  have valid {time : ℝ} {point : Base} (htime : time ∈ times) (hp : point ∈ K) :
      ContDiffAt ℝ 1 F (time, point) := hsub ⟨htinc htime, subset_of_mem_nhdsSet hregion hp⟩
  exact Cartan.Variation.hasDerivAt_setIntegral_compact ht hK ht0
    (fun p hp => (valid hp.1 hp.2).continuousAt.continuousWithinAt)
    (fun p hp => (Cartan.Variation.contDiffAt_amplitudeDerivative (order := 0)
      (by simpa using valid hp.1 hp.2)).continuousAt.continuousWithinAt)
    (fun time ht' point hp => Cartan.Variation.hasDerivAt_amplitudeSlice
      ((valid ht' hp).differentiableAt (by simp)))

end Cartan.GaussianSection
