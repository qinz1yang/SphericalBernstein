import Cartan.Lib.FoldedContactTestIntegral
import Cartan.Lib.CompactParameterHessian

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedGateCompactTestDerivative

open Folded FoldedContactTestIntegral Variation

abbrev Site := ℝ × ℝ

theorem chamber_on_support (test : chamberTests) {field : Site → ℝ}
    (regular : ∀ site ∈ tsupport test.val, ContinuousAt field site)
    (outside : ∀ site ∉ tsupport test.val, field site = 0) :
    chamber field = ∫ site in tsupport test.val, field site := by
  have continuous : Continuous field := continuous_iff_continuousAt.mpr fun site => by
    by_cases member : site ∈ tsupport test.val
    · exact regular site member
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport test.val).isOpen_compl.mem_nhds member] with point hp using outside point hp
  rw [chamber_eq (integrable_of_test test continuous.continuousOn outside), CylinderTestJets.stripMeasure_eq]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioo)
    (CylinderChamberDensity.test_properties test).2.2 (fun point member => outside point member.2)

theorem hasDerivAt_chamber (test : chamberTests) {density : ℝ × Site → ℝ} {rate : Site → ℝ}
    (smooth : ∀ site ∈ tsupport test.val, ContDiffAt ℝ 1 density (0, site))
    (outside : ∀ amp site, site ∉ tsupport test.val → density (amp, site) = 0)
    (atZero : ∀ site ∈ tsupport test.val, HasDerivAt (fun amp => density (amp, site)) (rate site) 0)
    (rateOutside : ∀ site ∉ tsupport test.val, rate site = 0) :
    HasDerivAt (fun amp => chamber (fun site => density (amp, site))) (chamber rate) 0 := by
  let carrier := tsupport test.val
  have compact : IsCompact carrier := (CylinderChamberDensity.test_properties test).2.1
  let good := {point : ℝ × Site | ContDiffAt ℝ 1 density point}
  have hood : good ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ carrier := compact.mem_prod_nhdsSet_of_forall fun site member => by
    rw [← nhds_prod_eq]
    exact (smooth site member).eventually (by decide)
  obtain ⟨amps, ampHood, sites, sitesHood, sub⟩ := Filter.mem_prod_iff.mp hood
  obtain ⟨times, ⟨timeHood, timesCompact⟩, inAmps⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp ampHood
  have valid {amp site} (ht : amp ∈ times) (hs : site ∈ carrier) : ContDiffAt ℝ 1 density (amp, site) :=
    sub ⟨inAmps ht, subset_of_mem_nhdsSet sitesHood hs⟩
  have equivRate (site) (hs : site ∈ carrier) : amplitudeDerivative density (0, site) = rate site :=
    (hasDerivAt_amplitudeSlice (smooth site hs |>.differentiableAt one_ne_zero)).unique (atZero site hs)
  have law := hasDerivAt_setIntegral_compact (measure := volume) (density := density)
    (density' := amplitudeDerivative density) timesCompact compact timeHood
    (fun point member => (valid member.1 member.2).continuousAt.continuousWithinAt)
    (fun point member => ((valid member.1 member.2).continuousAt_fderiv one_ne_zero |>.clm_apply continuousAt_const).continuousWithinAt)
    (fun amp ht site hs => hasDerivAt_amplitudeSlice ((valid ht hs).differentiableAt one_ne_zero))
  have rateRep : chamber rate = ∫ site in carrier, amplitudeDerivative density (0, site) := by
    let canonical := fun site : Site => amplitudeDerivative density (0, site)
    have canonicalOutside (site : Site) (out : site ∉ carrier) : canonical site = 0 := by
      have vanish : density =ᶠ[𝓝 (0, site)] fun _ => (0 : ℝ) := by
        filter_upwards [continuous_snd.continuousAt ((isClosed_tsupport test.val).isOpen_compl.mem_nhds out)] with arg ha using outside arg.1 arg.2 ha
      rw [show canonical site = fderiv ℝ density (0, site) (1, 0) from rfl, vanish.fderiv_eq,
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0, site)).fderiv, _root_.zero_apply]
    have same : rate = canonical := funext fun site => by
      by_cases hs : site ∈ carrier
      · exact (equivRate site hs).symm
      · exact (rateOutside site hs).trans (canonicalOutside site hs).symm
    rw [same]
    exact chamber_on_support test (fun site hs =>
      (((smooth site hs).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
        (continuous_const.prodMk continuous_id).continuousAt) canonicalOutside
  rw [rateRep]
  apply law.congr_of_eventuallyEq
  filter_upwards [timeHood] with amp ht
  exact chamber_on_support test (fun site hs => (valid ht hs).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt) (outside amp)

end Cartan.FoldedGateCompactTestDerivative
