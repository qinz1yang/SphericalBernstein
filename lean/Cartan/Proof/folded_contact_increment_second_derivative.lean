import Cartan.Spec.folded_contact_increment_second_derivative
import Cartan.Lib.CompactParameterHessian
import Cartan.Lib.FoldedContactTestIntegral

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedChamberAreaPath SharpContinuation

theorem folded_contact_increment_second_derivative :
    Cartan.Spec.folded_contact_increment_second_derivative := by
  intro param sectionMap height test regular
  let support := tsupport test.val
  let density := lineDensity param sectionMap height test
  let increment : ℝ × (ℝ × ℝ) → ℝ := fun pair => density pair.1 pair.2 - density 0 pair.2
  let coefficient : ℝ × ℝ → ℝ := fun site => deriv (deriv (fun amp => density amp site)) 0
  obtain ⟨_, compact, inside⟩ := CylinderChamberDensity.test_properties test
  have constant_off (site : ℝ × ℝ) (outside : site ∉ support) :
      (fun amp => density amp site) = fun _ => density 0 site := by
    have value := image_eq_zero_of_notMem_tsupport outside
    have differential := fderiv_of_notMem_tsupport ℝ outside
    have radial := (CylinderChamberDensity.radial_hasDerivAt test site.1 site.2).deriv
    have angular : deriv (testField test site.1) site.2 = 0 := by
      change deriv (fun label => test.val (site.1, label)) site.2 = 0
      rw [(CylinderChamberDensity.angular_hasDerivAt test site.1 site.2).deriv]
      simp [CylinderChamberDensity.angularD, differential]
    funext amp
    simp [density, lineDensity, testField, derivAxis, radial, angular,
      CylinderChamberDensity.radialD, differential, value]
  have smooth : ∀ site ∈ support, ContDiffAt ℝ 2 increment (0, site) := by
    intro site member
    exact (regular site member).sub ((regular site member).comp (x := (0, site))
      (contDiffAt_const.prodMk contDiffAt_snd))
  have pointwise (site : ℝ × ℝ) (member : site ∈ support) :
      HasDerivAt (deriv (fun amp => increment (amp, site))) (coefficient site) 0 := by
    have slice : ContDiffAt ℝ 2 (fun amp => density amp site) 0 :=
      (regular site member).comp (x := (0 : ℝ)) (contDiffAt_id.prodMk contDiffAt_const)
    have sub_deriv : deriv (fun amp => increment (amp, site)) =
        deriv (fun amp => density amp site) := by
      funext amp
      exact deriv_sub_const (f := fun time => density time site) (x := amp) (density 0 site)
    rw [sub_deriv]
    exact ((slice.derivWithin (m := 1) le_rfl).differentiableAt (by decide)).hasDerivAt
  have chamber_eq_support {field : ℝ × ℝ → ℝ}
      (continuous : ∀ site ∈ support, ContinuousAt field site)
      (zero : ∀ site ∉ support, field site = 0) :
      FoldedContactTestIntegral.chamber field = ∫ site in support, field site := by
    have eq_restrict : ∀ {region : Set (ℝ × ℝ)}, MeasurableSet region → support ⊆ region →
        (∫ site in region, field site) = ∫ site, field site := by
      intro region measurable subset
      rw [← integral_indicator measurable]
      apply integral_congr_ae
      filter_upwards [] with site
      by_cases member : site ∈ region
      · exact indicator_of_mem member _
      · rw [indicator_of_notMem member, zero site (fun hs => member (subset hs))]
    have global : Continuous field := by
      apply continuous_iff_continuousAt.mpr
      intro site
      by_cases member : site ∈ support
      · exact continuous site member
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport test.val).isOpen_compl.mem_nhds member] with point hp
        exact zero point hp
    have fieldSupport : HasCompactSupport field := compact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun site active => by_contra fun outside => active (zero site outside))
        (isClosed_tsupport _))
    rw [FoldedContactTestIntegral.chamber_eq (by
      rw [CylinderTestJets.stripMeasure_eq]
      exact (global.integrable_of_hasCompactSupport fieldSupport).integrableOn),
      CylinderTestJets.stripMeasure_eq, eq_restrict (isOpen_univ.prod isOpen_Ioo).measurableSet inside,
      eq_restrict (isClosed_tsupport test.val).measurableSet Subset.rfl]
  have hessian_eq : areaHessian param sectionMap height test =
      ∫ site in support, 3 * coefficient site := by
    change FoldedContactTestIntegral.chamber (fun site => 3 * coefficient site) = _
    apply chamber_eq_support
    · intro site member
      let slope := Variation.amplitudeDerivative (Function.uncurry density)
      let accel := Variation.amplitudeDerivative slope
      have slopeSmooth {point : ℝ × (ℝ × ℝ)}
          (good : ContDiffAt ℝ 2 (Function.uncurry density) point) :
          ContDiffAt ℝ 1 slope point := Variation.contDiffAt_amplitudeDerivative good
      have accelContinuous : ContinuousAt (fun arg => accel (0, arg)) site :=
        ((Variation.contDiffAt_amplitudeDerivative (order := 0)
          (slopeSmooth (regular site member))).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt)
      have same (point : ℝ × ℝ) (good : ContDiffAt ℝ 2 (Function.uncurry density) (0, point)) :
          accel (0, point) = coefficient point := by
        have path : Tendsto (fun amp : ℝ => (amp, point)) (𝓝 0) (𝓝 (0, point)) :=
          (continuous_id.prodMk continuous_const).continuousAt
        have first : (fun amp => slope (amp, point)) =ᶠ[𝓝 0] deriv (fun amp => density amp point) := by
          filter_upwards [path.eventually (good.eventually (by decide))] with amp diff
          exact (Variation.hasDerivAt_amplitudeSlice (diff.differentiableAt (by decide))).deriv.symm
        have derivative := Variation.hasDerivAt_amplitudeSlice
          ((slopeSmooth good).differentiableAt (by decide))
        exact (derivative.congr_of_eventuallyEq first.symm).deriv.symm
      apply ((continuousAt_const (y := (3 : ℝ))).mul accelContinuous).congr_of_eventuallyEq
      have path : Tendsto (fun point : ℝ × ℝ => ((0 : ℝ), point)) (𝓝 site) (𝓝 (0, site)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [path.eventually ((regular site member).eventually (by decide))] with point good
      change 3 * coefficient point = 3 * accel (0, point)
      rw [same point good]
    · intro site outside
      simp [coefficient, constant_off site outside]
  have integral_deriv := Variation.hasDerivAt_deriv_weighted_setIntegral
    (measure := (volume : Measure (ℝ × ℝ))) compact
    (weight := fun _ => 3) continuousOn_const smooth pointwise
  rw [hessian_eq]
  refine integral_deriv.congr_of_eventuallyEq ?_
  have near : ∀ᶠ amp in 𝓝 (0 : ℝ), ∀ site ∈ support, ContDiffAt ℝ 2 increment (amp, site) := by
    have good : {point : ℝ × (ℝ × ℝ) | ContDiffAt ℝ 2 increment point} ∈
        𝓝 (0 : ℝ) ×ˢ 𝓝ˢ support := compact.mem_prod_nhdsSet_of_forall fun site member => by
      rw [← nhds_prod_eq]
      exact (smooth site member).eventually (by decide)
    obtain ⟨times, timesNear, region, regionNear, subset⟩ := Filter.mem_prod_iff.mp good
    filter_upwards [timesNear] with amp member site hs
    exact subset ⟨member, subset_of_mem_nhdsSet regionNear hs⟩
  apply Filter.EventuallyEq.deriv
  filter_upwards [near] with amp ampSmooth
  change FoldedContactTestIntegral.chamber (fun site => 3 * increment (amp, site)) =
    ∫ site in support, 3 * increment (amp, site)
  apply chamber_eq_support
  · exact fun site member => continuousAt_const.mul ((ampSmooth site member).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)
  · intro site outside
    simp [increment, congrFun (constant_off site outside) amp]

end Cartan.Proof
