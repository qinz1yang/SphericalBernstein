import Mathlib
import Cartan.Lib.InteriorSobolev.Calculus.MeanValueInequality
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient.Basic

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace Cartan.TraceRegularity.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def diffQuot (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x =>
    if h = 0 then 0 else
      (v (x + h • EuclideanSpace.single i 1) - v x) / h

protected noncomputable def translate (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x => v (x + h • EuclideanSpace.single i 1)

omit [NeZero d] in
@[simp] lemma diffQuot_zero_h (i : Fin d) (v : E → ℝ) :
    diffQuot i 0 v = 0 := by
  ext x
  simp [diffQuot]

omit [NeZero d] in
lemma diffQuot_apply_of_ne (i : Fin d) {h : ℝ} (hh : h ≠ 0) (v : E → ℝ)
    (x : E) :
    diffQuot i h v x =
      (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
  simp [diffQuot, hh]

omit [NeZero d] in
lemma diffQuot_eq_translate_sub_div (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (v : E → ℝ) :
    diffQuot i h v = fun x => (Sobolev.translate i h v x - v x) / h := by
  ext x
  simp [diffQuot, Sobolev.translate, hh]

omit [NeZero d] in
lemma continuous_translate (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (Sobolev.translate i h v) := by
  have hadd : Continuous (fun x : E => x + h • EuclideanSpace.single i 1) :=
    continuous_id.add continuous_const
  exact hv.comp hadd

omit [NeZero d] in
lemma continuous_diffQuot_of_continuous (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (diffQuot i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact continuous_const
  · have hT : Continuous (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      continuous_translate (d := d) i h hv
    have hd : Continuous
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      (hT.sub hv).div_const h
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma aestronglyMeasurable_diffQuot
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (diffQuot i h v) volume := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact aestronglyMeasurable_const
  · have hMP : MeasurePreserving
        (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
      measurePreserving_add_right volume _
    have hT : AEStronglyMeasurable
        (fun x : E => v (x + h • EuclideanSpace.single i 1)) volume :=
      hv.comp_measurePreserving hMP
    have hd : AEStronglyMeasurable
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h)
        volume := by
      have hSub : AEStronglyMeasurable
          (fun x : E => v (x + h • EuclideanSpace.single i 1) - v x) volume :=
        hT.sub hv
      have heq_div :
          (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) / h) =
            (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) * h⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [heq_div]
      exact hSub.mul_const h⁻¹
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma tendsto_diffQuot_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) (x : E) :
    Tendsto (fun h : ℝ => diffQuot i h v x) (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ v x) (EuclideanSpace.single i 1))) := by
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hLineDiff :
      HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h_smulRight : HasDerivAt (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
    simpa using h_smulRight.const_add x
  have hv_at : HasFDerivAt v (fderiv ℝ v x) x :=
    (hdiff x).hasFDerivAt
  have hComp :
      HasDerivAt (fun t : ℝ => v (x + t • e))
        ((fderiv ℝ v x) e) 0 := by
    have : x + (0 : ℝ) • e = x := by simp
    have hv_at_at0 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e) := by
      rw [this]; exact hv_at
    exact hv_at_at0.comp_hasDerivAt 0 hLineDiff
  have hpre :
      Tendsto (fun t : ℝ =>
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
          (fun s : ℝ => v (x + s • e)) 0))
        (𝓝[≠] 0)
        (𝓝 ((fderiv ℝ v x) e)) :=
    hComp.tendsto_slope_zero
  have hCong :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
              (fun s : ℝ => v (x + s • e)) 0) =
          diffQuot i t v x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht0 : t ≠ 0 := ht
    change t⁻¹ • (v (x + (0 + t) • e) - v (x + (0 : ℝ) • e)) = diffQuot i t v x
    have h0 : x + (0 : ℝ) • e = x := by simp
    have h1 : (0 : ℝ) + t = t := by ring
    simp only [h0, h1, smul_eq_mul, diffQuot, ht0, ↓reduceIte, e]
    rw [div_eq_inv_mul]
  exact hpre.congr' hCong

omit [NeZero d] in
private lemma measurePreserving_translate (i : Fin d) (h : ℝ) :
    MeasurePreserving
      (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
  measurePreserving_add_right volume _

omit [NeZero d] in
lemma memLp_translate
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (Sobolev.translate i h v) p volume := by
  have hMP := measurePreserving_translate (d := d) i h
  rw [memLp_iff]
  unfold Sobolev.translate
  have h_eq :
      eLpNorm (fun x : E => v (x + h • EuclideanSpace.single i 1)) p volume =
        eLpNorm v p volume :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hMP
  rw [h_eq]; exact hv.eLpNorm_lt_top

omit [NeZero d] in
theorem memLp_diffQuot
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (diffQuot i h v) p volume := by
  by_cases hh : h = 0
  · subst h
    rw [diffQuot_zero_h]
    exact MemLp.zero
  · rw [diffQuot_eq_translate_sub_div i hh]
    simpa only [Pi.sub_apply, div_eq_mul_inv] using
      ((memLp_translate i h hv).sub hv).mul_const h⁻¹

omit [NeZero d] in
theorem integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, diffQuot i h f x * g x ∂(volume : Measure E) =
      -∫ x, f x * diffQuot i (-h) g x ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  let T : E ≃ᵐ E := MeasurableEquiv.addRight (h • e)
  have hT : MeasurePreserving T volume volume := by
    change MeasurePreserving (fun x : E => x + h • e) volume volume
    exact measurePreserving_add_right volume _
  have hT_apply : ∀ x : E, T x = x + h • e := fun x => rfl
  have hTsymm_apply : ∀ x : E, T.symm x = x - h • e := by
    intro x
    simp [T, sub_eq_add_neg]
  have hpoint1 : ∀ x : E, diffQuot i h f x = (f (T x) - f x) / h := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i hh f x, hT_apply]
  have hpoint2 : ∀ x : E, diffQuot i (-h) g x = (g x - g (T.symm x)) / h := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i (neg_ne_zero.mpr hh) g x, hTsymm_apply]
    simp only [neg_smul, sub_eq_add_neg]
    field_simp
    ring
  have hgen := MeasureTheory.integral_slope_mul_eq_neg_integral_mul_slope T hT hf hg hh
  rw [show (fun x => diffQuot i h f x * g x) =
      (fun x => ((f (T x) - f x) / h) * g x) from by
    funext x
    rw [hpoint1]]
  rw [show (fun x => f x * diffQuot i (-h) g x) =
      (fun x => f x * ((g x - g (T.symm x)) / h)) from by
    funext x
    rw [hpoint2]]
  exact hgen

omit [NeZero d] in
lemma diffQuot_eq_integral_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    diffQuot i h v x =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set γ : ℝ → E := fun s => x + (s * h) • e with hγ_def
  have hγ_deriv : ∀ s, HasDerivAt γ (h • e) s := by
    intro s
    have h_mul_pre : HasDerivAt (fun t : ℝ => t * h) (1 * h) s :=
      (hasDerivAt_id s).mul_const h
    have h_mul : HasDerivAt (fun t : ℝ => t * h) h s := by
      simpa using h_mul_pre
    have hsmul : HasDerivAt (fun t : ℝ => (t * h) • e) (h • e) s := by
      simpa using h_mul.smul_const e
    simpa [γ] using hsmul.const_add x
  have hcomp_deriv : ∀ s, HasDerivAt (v ∘ γ)
      ((fderiv ℝ v (γ s)) (h • e)) s := by
    intro s
    have hv_at : HasFDerivAt v (fderiv ℝ v (γ s)) (γ s) :=
      (hdiff (γ s)).hasFDerivAt
    have h_comp : HasDerivAt (fun t : ℝ => v (γ t))
        ((fderiv ℝ v (γ s)) (h • e)) s :=
      hv_at.comp_hasDerivAt s (hγ_deriv s)
    exact h_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hcomp_deriv_factored : ∀ s,
      HasDerivAt (v ∘ γ) (h * (fderiv ℝ v (γ s)) e) s := by
    intro s
    have hcd := hcomp_deriv s
    have hfact : (fderiv ℝ v (γ s)) (h • e) = h * (fderiv ℝ v (γ s)) e := by
      rw [(fderiv ℝ v (γ s)).map_smul, smul_eq_mul]
    rw [hfact] at hcd
    exact hcd
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hint_cont : Continuous (fun s : ℝ => (fderiv ℝ v (γ s)) e) :=
    (hfd_cont.comp hγ_cont).clm_apply continuous_const
  have h_intervalInt :
      IntervalIntegrable (fun s : ℝ => h * (fderiv ℝ v (γ s)) e)
        (volume : Measure ℝ) 0 1 := by
    refine (Continuous.continuousOn ?_).intervalIntegrable
    exact continuous_const.mul hint_cont
  have hFTC :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        (v ∘ γ) 1 - (v ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v ∘ γ) (f' := fun s => h * (fderiv ℝ v (γ s)) e)
      (a := 0) (b := 1) (fun s _ => hcomp_deriv_factored s) h_intervalInt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x + h • e := by
    simp [γ, one_mul]
  have hIoc :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hPullConst :
      ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e =
        h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [integral_const_mul]
  have hCombined :
      h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        v (x + h • e) - v x := by
    rw [← hPullConst, ← hIoc, hFTC, Function.comp, Function.comp, hγ0, hγ1]
  have hdiv : ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        (v (x + h • e) - v x) / h := by
    have h1 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          (v (x + h • e) - v x) / h := by
      rw [hCombined]
    have h2 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
      rw [mul_comm, mul_div_assoc, div_self hh, mul_one]
    rw [← h2, h1]
  have hrewrite_goal :
      diffQuot i h v x =
        ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [diffQuot_apply_of_ne (d := d) i hh v x]
    rw [hdiv]
  rw [hrewrite_goal]

omit [NeZero d] in
lemma sq_diffQuot_le_integral_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    (diffQuot i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hmain :=
    Cartan.TraceRegularity.Analysis.Calculus.sq_slope_le_integral_sq_fderiv
      (f := v) hv (x := x) (v := h • e)
  have hLHS : (v (x + h • e) - v x) ^ 2 = h ^ 2 * (diffQuot i h v x) ^ 2 := by
    rw [diffQuot_apply_of_ne (d := d) i hh v x]
    field_simp
    ring
  have hRHS : (∫ t in (0 : ℝ)..1, ‖(fderiv ℝ v (x + t • (h • e))) (h • e)‖ ^ 2) =
      h ^ 2 * ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2 := by
    have hcongr : (∫ t in (0 : ℝ)..1, ‖(fderiv ℝ v (x + t • (h • e))) (h • e)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, h ^ 2 * ((fderiv ℝ v (x + (t * h) • e)) e) ^ 2 := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      have ht : t • (h • e) = (t * h) • e := by rw [smul_smul]
      rw [ht]
      have hmap : (fderiv ℝ v (x + (t * h) • e)) (h • e) =
          h • ((fderiv ℝ v (x + (t * h) • e)) e) :=
        ContinuousLinearMap.map_smul (fderiv ℝ v (x + (t * h) • e)) h e
      rw [hmap, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  rw [hLHS, hRHS] at hmain
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  exact (mul_le_mul_iff_of_pos_left hh2).mp hmain

end Cartan.TraceRegularity.Analysis.Sobolev
