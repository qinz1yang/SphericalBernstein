import Mathlib

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.Variation

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [MeasurableSpace Base] [BorelSpace Base] {measure : Measure Base}
  [IsFiniteMeasureOnCompacts measure]

theorem hasDerivAt_setIntegral_compact {times : Set ℝ} {support : Set Base} {atTime : ℝ}
    {density density' : ℝ × Base → ℝ} (ht : IsCompact times) (hk : IsCompact support)
    (htime : times ∈ 𝓝 atTime) (hc : ContinuousOn density (times ×ˢ support))
    (hc' : ContinuousOn density' (times ×ˢ support))
    (hd : ∀ time ∈ times, ∀ point ∈ support,
      HasDerivAt (fun amp => density (amp, point)) (density' (time, point)) time) :
    HasDerivAt (fun time => ∫ point in support, density (time, point) ∂measure)
      (∫ point in support, density' (atTime, point) ∂measure) atTime := by
  have hslice {field : ℝ × Base → ℝ} (hs : ContinuousOn field (times ×ˢ support))
      {time : ℝ} (hts : time ∈ times) : IntegrableOn (fun point => field (time, point)) support measure :=
    ContinuousOn.integrableOn_compact hk (hs.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hp => ⟨hts, hp⟩))
  obtain ⟨bound, hbound⟩ := (ht.prod hk).bddAbove_image hc'.norm
  have hfin : IsFiniteMeasure (measure.restrict support) := ⟨by simpa using hk.measure_lt_top (μ := measure)⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure.restrict support)
    (F := fun t p => density (t,p)) (F' := fun t p => density' (t,p)) (bound := fun _ => bound) htime
    (Filter.Eventually.mono htime fun t hts => (hslice hc hts).aestronglyMeasurable) (hslice hc (mem_of_mem_nhds htime))
    (hslice hc' (mem_of_mem_nhds htime)).aestronglyMeasurable _ (integrable_const _) _).2
  · filter_upwards [ae_restrict_mem (μ := measure) hk.measurableSet] with point hp time hts
    exact hbound ⟨(time, point), ⟨hts, hp⟩, rfl⟩
  · filter_upwards [ae_restrict_mem (μ := measure) hk.measurableSet] with point hp time hts
    exact hd time hts point hp

def amplitudeDerivative (field : ℝ × Base → ℝ) (point : ℝ × Base) : ℝ :=
  fderiv ℝ field point (1, 0)

theorem hasDerivAt_amplitudeSlice {field : ℝ × Base → ℝ} {point : ℝ × Base}
    (hd : DifferentiableAt ℝ field point) :
    HasDerivAt (fun t => field (t, point.2)) (amplitudeDerivative field point) point.1 :=
  hd.hasFDerivAt.comp_hasDerivAt point.1 (hasFDerivAt_prodMk_left point.1 point.2).hasDerivAt

theorem contDiffAt_amplitudeDerivative {field : ℝ × Base → ℝ} {point : ℝ × Base}
    {order : ℕ∞ω} (hc : ContDiffAt ℝ (order + 1) field point) :
    ContDiffAt ℝ order (amplitudeDerivative field) point :=
  (hc.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem hasDerivAt_deriv_weighted_setIntegral {support : Set Base} (hk : IsCompact support)
    {field : ℝ × Base → ℝ} {weight coefficient : Base → ℝ}
    (hw : ContinuousOn weight support) (hs : ∀ point ∈ support, ContDiffAt ℝ 2 field (0, point))
    (hpoint : ∀ point ∈ support, HasDerivAt (deriv (fun amp => field (amp, point))) (coefficient point) 0) :
    HasDerivAt (deriv (fun amp => ∫ point in support, weight point * field (amp, point) ∂measure))
      (∫ point in support, weight point * coefficient point ∂measure) 0 := by
  let good := {p : ℝ × Base | ContDiffAt ℝ 2 field p}
  have hgood : good ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ support := hk.mem_prod_nhdsSet_of_forall fun p hp => by
    rw [← nhds_prod_eq]
    exact (hs p hp).eventually (by decide)
  obtain ⟨around, haround, region, hregion, hsub⟩ := Filter.mem_prod_iff.mp hgood
  obtain ⟨times, ⟨ht0, ht⟩, htinc⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp haround
  have valid {time : ℝ} {point : Base} (htime : time ∈ times) (hp : point ∈ support) :
      ContDiffAt ℝ 2 field (time, point) := hsub ⟨htinc htime, subset_of_mem_nhdsSet hregion hp⟩
  let slope := amplitudeDerivative field
  let accel := amplitudeDerivative slope
  have hslope {p : ℝ × Base} (hc : ContDiffAt ℝ 2 field p) : ContDiffAt ℝ 1 slope p :=
    contDiffAt_amplitudeDerivative (order := 1) hc
  have haccel {p : ℝ × Base} (hc : ContDiffAt ℝ 2 field p) : ContinuousAt accel p :=
    (contDiffAt_amplitudeDerivative (order := 0) (hslope hc)).continuousAt
  have weightCont : ContinuousOn (fun p : ℝ × Base => weight p.2) (times ×ˢ support) :=
    hw.comp continuous_snd.continuousOn fun _ hp => hp.2
  have weighted {g : ℝ × Base → ℝ} (hg : ∀ p ∈ times ×ˢ support, ContinuousAt g p) :
      ContinuousOn (fun p => weight p.2 * g p) (times ×ˢ support) :=
    weightCont.mul fun p hp => (hg p hp).continuousWithinAt
  have slopeCont := weighted (g := slope) fun _ hp => (hslope (valid hp.1 hp.2)).continuousAt
  have dIntegral {t : ℝ} (htime : times ∈ 𝓝 t) := hasDerivAt_setIntegral_compact (measure := measure) ht hk htime
    (weighted (g := field) fun _ hp => (valid hp.1 hp.2).continuousAt) slopeCont
    (fun time ht' point hp => (hasDerivAt_amplitudeSlice (valid ht' hp |>.differentiableAt (by decide))).const_mul (weight point))
  have dd := hasDerivAt_setIntegral_compact (measure := measure) ht hk ht0 slopeCont
    (weighted (g := accel) fun _ hp => haccel (valid hp.1 hp.2))
    (fun time ht' point hp => (hasDerivAt_amplitudeSlice ((hslope (valid ht' hp)).differentiableAt (by decide))).const_mul (weight point))
  have eqAccel (point : Base) (hp : point ∈ support) : accel (0, point) = coefficient point := by
    apply HasDerivAt.unique _ (hpoint point hp)
    apply (hasDerivAt_amplitudeSlice ((hslope (hs point hp)).differentiableAt (by decide))).congr_of_eventuallyEq
    filter_upwards [ht0] with time ht'
    exact (hasDerivAt_amplitudeSlice ((valid ht' hp).differentiableAt (by decide))).deriv
  apply (dd.congr_deriv (setIntegral_congr_fun hk.measurableSet (fun p hp => congrArg (weight p * ·) (eqAccel p hp)))).congr_of_eventuallyEq
  filter_upwards [eventually_mem_nhds_iff.mpr ht0] with t ht'
  exact (dIntegral ht').deriv

end Cartan.Variation
