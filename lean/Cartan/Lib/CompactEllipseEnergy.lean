import Cartan.Lib.QuarterLobattoTransfer

noncomputable section

open Filter MeasureTheory Set Metric Complex
open scoped Topology Real ENNReal

namespace Cartan.CompactEllipseEnergy

open QuarterLobattoTransfer

variable {site : Type*} [TopologicalSpace site] [T2Space site] [MeasurableSpace site]
  [OpensMeasurableSpace site] {mass : Measure site} [IsFiniteMeasureOnCompacts mass]

theorem compact_test_holomorphic {patch : Set site} (compact : IsCompact patch)
    {family slope : ℂ → site → ℂ} (cont : ∀ param, ContinuousOn (family param) patch)
    (joint : ContinuousOn (Function.uncurry slope) (univ ×ˢ patch))
    (derivative : ∀ pos ∈ patch, ∀ param, HasDerivAt (fun arg => family arg pos) (slope param pos) param) :
    Differentiable ℂ (fun param => ∫ pos in patch, family param pos ∂mass) := by
  intro center
  have compact_prod := (isCompact_closedBall center 1).prod compact
  obtain ⟨bound, hb⟩ := compact_prod.exists_bound_of_continuousOn (f := Function.uncurry slope)
    (joint.mono (prod_mono (subset_univ _) Subset.rfl))
  have slice : ContinuousOn (slope center) patch :=
    joint.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨mem_univ _, h⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := mass.restrict patch)
    (F := family) (F' := slope) (bound := fun _ => bound) (closedBall_mem_nhds center zero_lt_one)
    (.of_forall fun param => (cont param).aestronglyMeasurable compact.isClosed.measurableSet)
    ((cont center).integrableOn_compact compact) (slice.aestronglyMeasurable compact.isClosed.measurableSet)
    ?_ ?_ ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem compact.isClosed.measurableSet] with pos hp param hm
    exact hb (param, pos) ⟨hm, hp⟩
  · haveI : IsFiniteMeasure (mass.restrict patch) := ⟨by simpa using compact.measure_lt_top (μ := mass)⟩
    exact integrable_const _
  · filter_upwards [ae_restrict_mem compact.isClosed.measurableSet] with pos hp param _
    exact derivative pos hp param

theorem integral_product_bound {scalar : Type*} [RCLike scalar] {patch : Set site}
    (compact : IsCompact patch) {first second : site → scalar} (hf : ContinuousOn first patch)
    (hs : ContinuousOn second patch) :
    ‖∫ pos in patch, first pos * second pos ∂mass‖ ≤
      √(∫ pos in patch, ‖first pos‖ ^ 2 ∂mass) * √(∫ pos in patch, ‖second pos‖ ^ 2 ∂mass) := by
  have mem {field : site → scalar} (hc : ContinuousOn field patch) : MemLp field 2 (mass.restrict patch) :=
    (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable compact.isClosed.measurableSet)).2
      ((hc.norm.pow 2).integrableOn_compact compact)
  have conjugate : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have compare := integral_mul_norm_le_Lp_mul_Lq conjugate (f := first) (g := second) (μ := mass.restrict patch)
    (by simpa using mem hf) (by simpa using mem hs)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact (norm_integral_le_integral_norm _).trans (by simpa [norm_mul] using compare)

theorem compact_real_energy {patch : Set site} (compact : IsCompact patch)
    {family slope : ℂ → site → ℂ} (cont : ∀ param, ContinuousOn (family param) patch)
    (joint : ContinuousOn (Function.uncurry slope) (univ ×ˢ patch))
    (derivative : ∀ pos ∈ patch, ∀ param, HasDerivAt (fun arg => family arg pos) (slope param pos) param)
    (boundary : ∀ root : ℂ, ‖root‖ = 8 →
      ∫⁻ pos in patch, ENNReal.ofReal (‖family (AxialSampling.joukowski root) pos‖ ^ 2) ∂mass ≤
        ENNReal.ofReal ((2 ^ 227 : ℝ) ^ 2))
    (nodes : ∀ index : Fin 129,
      ∫⁻ pos in patch, ENNReal.ofReal ((family (Real.cos (angle 128 index)) pos).re ^ 2) ∂mass ≤
        ENNReal.ofReal ((12 * energyRoot) ^ 2))
    {point : ℝ} (member : point ∈ Icc (-1 : ℝ) 1) :
    ∫⁻ pos in patch, ENNReal.ofReal ((family point pos).re ^ 2) ∂mass ≤
      ENNReal.ofReal ((351 / 1000 / 2 ^ 52 : ℝ) ^ 2) := by
  let test (pos : site) : ℝ := (family point pos).re
  let result := ∫ pos in patch, test pos ^ 2 ∂mass
  let scale := √result
  let extension (param : ℂ) := ∫ pos in patch, (test pos : ℂ) * family param pos ∂mass
  have ctest : ContinuousOn test patch := continuous_re.comp_continuousOn (cont _)
  have cc : ContinuousOn (fun pos => (test pos : ℂ)) patch := continuous_ofReal.comp_continuousOn ctest
  have int (param : ℂ) : IntegrableOn (fun pos => (test pos : ℂ) * family param pos) patch mass :=
    ((cc.mul (cont param)).integrableOn_compact compact)
  have re_eq (param : ℂ) : (extension param).re = ∫ pos in patch, test pos * (family param pos).re ∂mass := by
    simpa [extension, RCLike.re_to_complex, Complex.re_ofReal_mul] using (integral_re (int param)).symm
  have entire : Differentiable ℂ extension := by
    apply compact_test_holomorphic compact (family := fun param pos => (test pos : ℂ) * family param pos)
      (slope := fun param pos => (test pos : ℂ) * slope param pos) (fun param => cc.mul (cont param))
    · exact (cc.comp continuous_snd.continuousOn (fun _ hm => hm.2)).mul joint
    · exact fun pos hp param => (derivative pos hp param).const_mul _
  have real_bound {field : site → ℝ} {bound : ℝ} (hc : ContinuousOn field patch) (hn : 0 ≤ bound)
      (h : ∫⁻ pos in patch, ENNReal.ofReal (field pos ^ 2) ∂mass ≤ ENNReal.ofReal (bound ^ 2)) :
      √(∫ pos in patch, field pos ^ 2 ∂mass) ≤ bound := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hn, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := mass.restrict patch) (f := fun pos => field pos ^ 2) ((hc.pow 2).integrableOn_compact compact)
      (.of_forall fun _ => sq_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h
  have scale_nn : 0 ≤ scale := Real.sqrt_nonneg _
  have ellipse : AxialSampling.ellipseBound extension 8 (2 ^ 227 * scale) := by
    refine ⟨by norm_num, by positivity, univ, isOpen_univ, fun _ _ _ => mem_univ _, entire.differentiableOn, ?_⟩
    intro root hr
    let param := AxialSampling.joukowski root
    have holder := integral_product_bound (mass := mass) compact cc (cont param)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at holder
    have bd := real_bound (cont param).norm (by positivity : 0 ≤ (2 : ℝ) ^ 227) (boundary root hr)
    exact holder.trans ((mul_le_mul_of_nonneg_left bd scale_nn).trans_eq (mul_comm _ _))
  have sample (index : Fin 129) : ‖Complex.reCLM (extension (Real.cos (angle 128 index)))‖ ≤
      12 * energyRoot * scale := by
    simp only [Complex.reCLM_apply, re_eq]
    let param : ℂ := Real.cos (angle 128 index)
    have cs := continuous_re.comp_continuousOn (cont param)
    have holder := integral_product_bound (mass := mass) compact ctest cs
    simp only [Real.norm_eq_abs, sq_abs] at holder ⊢
    have bd := real_bound cs (by unfold energyRoot; positivity : 0 ≤ 12 * energyRoot) (nodes index)
    exact holder.trans ((mul_le_mul_of_nonneg_left bd scale_nn).trans_eq (mul_comm _ _))
  have sampled := transfer Complex.reCLM extension (count := 128) (degree := 104) (by decide) (by decide)
    (by simp [Complex.reCLM_norm]) ellipse sample member
  have bound := sampled.trans (by simpa using energy_margin scale_nn)
  have nn : 0 ≤ result := integral_nonneg fun _ => sq_nonneg _
  have eqn : (extension point).re = result := by simpa [test, result, pow_two] using re_eq point
  rw [Complex.reCLM_apply, eqn, Real.norm_of_nonneg nn] at bound
  have sq_scale : scale ^ 2 = result := Real.sq_sqrt nn
  have scalar_bound : scale ≤ 351 / 1000 / 2 ^ 52 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < scale by linarith)]
  change ∫⁻ pos in patch, ENNReal.ofReal (test pos ^ 2) ∂mass ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := mass.restrict patch) (f := fun pos => test pos ^ 2) ((ctest.pow 2).integrableOn_compact compact)
    (.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change result ≤ _
  rw [← sq_scale]
  exact pow_le_pow_left₀ scale_nn scalar_bound 2

end Cartan.CompactEllipseEnergy
