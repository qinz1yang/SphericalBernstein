import Mathlib
import Cartan.Lib.InteriorSobolev.Integration.Lp.ContinuousOn
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open Cartan.TraceRegularity.Analysis.Sobolev
open scoped ENNReal NNReal Pointwise BigOperators InnerProductSpace RealInnerProductSpace

namespace Cartan.TraceRegularity.Analysis.Elliptic

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem translate_mem_of_support
    {Ω : Set E} {η : E → ℝ} (k : Fin d) (h : ℝ)
    (hηs : cthickening |h| (tsupport η) ⊆ Ω) {x : E} (hx : x ∈ tsupport η) :
    x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
  apply hηs
  apply closedBall_subset_cthickening hx |h|
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]

theorem diffQuot_indicator_eq_on_support
    {Ω : Set E} {η u : E → ℝ} (k : Fin d) (h : ℝ)
    (hηs : cthickening |h| (tsupport η) ⊆ Ω) {x : E} (hx : η x ≠ 0) :
    diffQuot k h (Ω.indicator u) x = diffQuot k h u x := by
  by_cases hh : h = 0
  · simp [hh]
  have hxs : x ∈ tsupport η := subset_tsupport η hx
  have hbase : x ∈ Ω := hηs (self_subset_cthickening _ hxs)
  have hshift : x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hηs
    apply closedBall_subset_cthickening hxs |h|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  simp only [diffQuot_apply_of_ne k hh, indicator_of_mem hbase, indicator_of_mem hshift]

theorem memLp_cutoff_mul_diffQuot
    {Ω : Set E} (hΩ : MeasurableSet Ω) {η u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hη : Continuous η) (hηc : HasCompactSupport η) (k : Fin d) (h : ℝ)
    (hηs : cthickening |h| (tsupport η) ⊆ Ω) :
    MemLp (fun x => η x * diffQuot k h u x) 2 volume := by
  have hu0 : MemLp (Ω.indicator u) 2 volume := (memLp_indicator_iff_restrict hΩ).mpr hu
  have h' : MemLp (fun x => η x * diffQuot k h (Ω.indicator u) x) 2 volume :=
    (hη.memLp_of_hasCompactSupport hηc (p := ∞)).fun_mul (memLp_diffQuot k h hu0)
  apply h'.ae_eq
  filter_upwards with x
  by_cases hx : η x = 0
  · simp [hx]
  · rw [diffQuot_indicator_eq_on_support k _ hηs hx]

private theorem memLp_indicator_translate_coeff
    {Ω : Set E} {η c : E → ℝ} (hηc : HasCompactSupport η)
    (hc : ContinuousOn c Ω) (k : Fin d) (h : ℝ)
    (hηs : cthickening |h| (tsupport η) ⊆ Ω) :
    MemLp ((tsupport η).indicator (Sobolev.translate k h c)) ∞ volume := by
  have hcont : ContinuousOn (Sobolev.translate k h c) (tsupport η) := by
    let shift : E → E := fun x => x + h • EuclideanSpace.single k 1
    have hs : Continuous shift := continuous_id.add continuous_const
    exact hc.comp hs.continuousOn (fun x hx => translate_mem_of_support k h hηs hx)
  exact (memLp_indicator_iff_restrict (isClosed_tsupport η).measurableSet).mpr
    (hcont.memLp_top_of_isCompact hηc (isClosed_tsupport η).measurableSet)

private theorem integral_sum_quadratic_ge
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : Type*} [Fintype ι]
    (A : ι → ι → α → ℝ) (v : ι → α → ℝ) {lam : ℝ}
    (hv : ∀ i, MemLp (v i) 2 μ) (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (hc : ∀ x, lam * ∑ i, (v i x) ^ 2 ≤ ∑ i, ∑ j, A i j x * v i x * v j x) :
    lam * (∫ x, ∑ i, (v i x) ^ 2 ∂μ) ≤
      ∑ i, ∑ j, ∫ x, A i j x * v i x * v j x ∂μ := by
  have hint (i j) : Integrable (fun x => A i j x * v i x * v j x) μ :=
    ((hA i j).fun_mul (r := 2) (hv i)).integrable_mul (hv j)
  rw [← integral_const_mul]
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact integral_mono ((integrable_finsetSum _ (fun i _ => (hv i).integrable_sq)).const_mul lam)
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))) hc

theorem integral_translate_mul_diffQuot_self_ge
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    {A : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ i j, ContinuousOn (A i j) Ω) {lam : ℝ}
    (hcoer : ∀ y ∈ Ω, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, (ξ i) ^ 2 ≤ ∑ i, ∑ j, A i j y * ξ i * ξ j)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (k : Fin d) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    lam * ∫ x, (η x) ^ 2 * ∑ i, (diffQuot k h (g i) x) ^ 2 ≤
      ∑ i, ∑ j, ∫ x, Sobolev.translate k h (A i j) x * (η x) ^ 2 *
        diffQuot k h (g i) x * diffQuot k h (g j) x := by
  let v : Fin d → E → ℝ := fun i x => η x * diffQuot k h (g i) x
  let C : Fin d → Fin d → E → ℝ := fun i j => (tsupport η).indicator (Sobolev.translate k h (A i j))
  have hv (i) : MemLp (v i) 2 volume :=
    memLp_cutoff_mul_diffQuot hΩ (hg i) hη hηc k h hηs
  have hC (i j) : MemLp (C i j) ∞ volume :=
    memLp_indicator_translate_coeff hηc (hA i j) k h hηs
  have hpoint (x : E) : lam * ∑ i, (v i x) ^ 2 ≤ ∑ i, ∑ j, C i j x * v i x * v j x := by
    by_cases hx : η x = 0
    · simp [v, hx]
    have hxs : x ∈ tsupport η := subset_tsupport η hx
    have hshift := translate_mem_of_support k h hηs hxs
    have htrans : ∀ i j, Sobolev.translate k h (A i j) x =
        A i j (x + h • EuclideanSpace.single k 1) := fun i j => rfl
    simpa only [C, indicator_of_mem hxs, v, htrans] using hcoer _ hshift (fun i => v i x)
  have heq1 : (fun x => ∑ i, (v i x) ^ 2) =
      fun x => (η x) ^ 2 * ∑ i, (diffQuot k h (g i) x) ^ 2 := by
    funext x
    simp only [v, mul_pow, Finset.mul_sum]
  have heq2 (i j) : (fun x => C i j x * v i x * v j x) =
      fun x => Sobolev.translate k h (A i j) x * (η x) ^ 2 *
        diffQuot k h (g i) x * diffQuot k h (g j) x := by
    funext x
    by_cases hx : η x = 0
    · simp [v, hx]
    · simp only [C, indicator_of_mem (subset_tsupport η hx), v]
      ring
  simpa only [heq1, heq2] using integral_sum_quadratic_ge volume C v hv hC hpoint

end Cartan.TraceRegularity.Analysis.Elliptic
