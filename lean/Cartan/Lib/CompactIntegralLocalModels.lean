import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.CompactIntegralLocalModels

open Cartan.Variation

variable {Base : Type*} [TopologicalSpace Base] {Coord : Type*}
  [NormedAddCommGroup Coord] [NormedSpace ℝ Coord] [MeasurableSpace Coord] [BorelSpace Coord]

def timeRate (density : ℝ × Base → ℝ) (point : ℝ × Base) :=
  deriv (fun time => density (time, point.2)) point.1

private theorem regular_near_model {density : ℝ × Base → ℝ} {point : ℝ × Base}
    {model : ℝ × Coord → ℝ} {coord : Base → Coord} (hc : Continuous coord)
    (smooth : ContDiffAt ℝ 2 model (point.1, coord point.2))
    (agree : density =ᶠ[𝓝 point] fun q => model (q.1, coord q.2)) :
    ∀ᶠ q in 𝓝 point, ContinuousAt density q ∧ ContinuousAt (timeRate density) q ∧
      HasDerivAt (fun time => density (time, q.2)) (timeRate density q) q.1 := by
  let lift := fun q : ℝ × Base => (q.1, coord q.2)
  have liftCont : Continuous lift := continuous_fst.prodMk (hc.comp continuous_snd)
  have localSmooth : ∀ᶠ q in 𝓝 point, ContDiffAt ℝ 2 model (lift q) :=
    liftCont.continuousAt (smooth.eventually (by decide))
  have localDeriv : ∀ᶠ q in 𝓝 point,
      HasDerivAt (fun time => density (time, q.2)) (amplitudeDerivative model (lift q)) q.1 := by
    filter_upwards [localSmooth, agree.eventuallyEq_nhds] with q hs he
    apply (hasDerivAt_amplitudeSlice (hs.differentiableAt (by decide))).congr_of_eventuallyEq
    exact he.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have localRate : timeRate density =ᶠ[𝓝 point] fun q => amplitudeDerivative model (lift q) :=
    localDeriv.mono fun _ hd => hd.deriv
  filter_upwards [localSmooth, localDeriv, agree.eventuallyEq_nhds, localRate.eventuallyEq_nhds]
    with q hs hd he hr
  refine ⟨(hs.continuousAt.comp (x := q) liftCont.continuousAt).congr_of_eventuallyEq he,
    ?_, hd.congr_deriv hd.deriv.symm⟩
  exact (((contDiffAt_amplitudeDerivative (order := 1) hs).continuousAt).comp
    (x := q) liftCont.continuousAt).congr_of_eventuallyEq hr

theorem hasDerivAt_integral_of_local_models [CompactSpace Base] [MeasurableSpace Base]
    [BorelSpace Base] {measure : Measure Base} [IsFiniteMeasure measure] {density : ℝ × Base → ℝ}
    {atTime : ℝ} (loc : ∀ point : Base, ∃ coord : Base → Coord, ∃ model : ℝ × Coord → ℝ,
      Continuous coord ∧ ContDiffAt ℝ 2 model (atTime, coord point) ∧
      density =ᶠ[𝓝 (atTime, point)] fun q => model (q.1, coord q.2)) :
    HasDerivAt (fun time => ∫ point, density (time, point) ∂measure)
      (∫ point, timeRate density (atTime, point) ∂measure) atTime := by
  let good := {q : ℝ × Base | ContinuousAt density q ∧ ContinuousAt (timeRate density) q ∧
    HasDerivAt (fun time => density (time, q.2)) (timeRate density q) q.1}
  have uniform : good ∈ 𝓝 atTime ×ˢ 𝓝ˢ (univ : Set Base) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro point _
    obtain ⟨coord, model, hc, hs, he⟩ := loc point
    rw [← nhds_prod_eq]
    exact regular_near_model hc hs he
  obtain ⟨around, near, region, allNear, sub⟩ := Filter.mem_prod_iff.mp uniform
  obtain ⟨times, ⟨timesNear, timesCompact⟩, timesSub⟩ := (compact_basis_nhds atTime).mem_iff.mp near
  have valid {time : ℝ} (ht : time ∈ times) (point : Base) : (time, point) ∈ good :=
    sub ⟨timesSub ht, subset_of_mem_nhdsSet allNear (mem_univ point)⟩
  have sliceCont {time : ℝ} (ht : time ∈ times) : Continuous (fun point => density (time, point)) :=
    continuous_iff_continuousAt.mpr fun point => (valid ht point).1.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have rateCont {time : ℝ} (ht : time ∈ times) : Continuous (fun point => timeRate density (time, point)) :=
    continuous_iff_continuousAt.mpr fun point => (valid ht point).2.1.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have joint : ContinuousOn (timeRate density) (times ×ˢ (univ : Set Base)) :=
    fun q hq => (valid hq.1 q.2).2.1.continuousWithinAt
  obtain ⟨bound, bounds⟩ := (timesCompact.prod isCompact_univ).bddAbove_image joint.norm
  have atMember := mem_of_mem_nhds timesNear
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (F := fun time point => density (time, point)) (F' := fun time point => timeRate density (time, point))
    (bound := fun _ => bound) timesNear (Filter.Eventually.mono timesNear fun _ ht => (sliceCont ht).aestronglyMeasurable)
    ((sliceCont atMember).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (rateCont atMember).aestronglyMeasurable (Eventually.of_forall fun point time ht =>
      bounds ⟨(time, point), ⟨ht, mem_univ _⟩, rfl⟩) (integrable_const _) (Eventually.of_forall
      fun point _ ht => (valid ht point).2.2)).2

end Cartan.CompactIntegralLocalModels
