import Cartan.Spec.angular_test_mass_le_energy
import Cartan.Lib.AngularCylinderInteriorCoordinates
import Cartan.Lib.AngularWeightInteriorContinuity
import Cartan.Lib.NormalPatchCovectorDescent

noncomputable section

open Filter Set Topology MeasureTheory Cartan.Round Cartan.Axial Cartan.NormalTube
open Cartan.NormalPatchSurfaceAnalysis Cartan.NormalPatchCovectorDescent
open Cartan.AngularCylinderInteriorCoordinates Cartan.AngularWeightInteriorContinuity
open Cartan.PatchCovectorMetricEnergy
open scoped ContDiff

namespace Cartan.Proof

private def testDensities (scale : ℝ) (surface : Set (Space 7)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (point : Space 7) : ℝ × ℝ :=
  let weight := compactWeight scale (axial point) (axial (normal point))
  let derivative := intrinsicSquared 5 surface (forward scale) speed point
  (weight * speed point ^ 2, weight * (speed point ^ 2 + derivative))

private theorem continuousOn_testDensities {scale : ℝ} (nonneg : 0 ≤ scale)
    {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7} {speed : Space 7 → ℝ}
    (reflected : Reflected surface normal) (test : InteriorTest surface normal speed) :
    ContinuousOn (testDensities scale (inSpace surface) normal speed) (inSpace surface) := by
  let sites := inSpace surface
  let densities := testDensities scale sites normal speed
  intro point member
  change ContinuousWithinAt densities sites point
  by_cases active : point ∈ closure (Function.support speed ∩ sites)
  · obtain ⟨⟨chart, base⟩, pointEq, domain, inside, param⟩ := reflected.1 point member
    change chart base = point at pointEq
    subst point
    have reference : IsNormalChart sites normal chart domain := ⟨param, ?_, reflected.2.1⟩
    case refine_1 =>
      rintro _ ⟨site, _, rfl⟩
      simpa using site.2
    have band : axial (chart base) ∈ Ioo 0 1 := by
      obtain ⟨site, onSurface, eq⟩ := member
      exact eq ▸ (test.2 site onSurface (eq.symm ▸ active)).1.2
    have unitNear : ∀ᶠ coord in 𝓝 base, ‖chart coord‖ = 1 :=
      (reference.eventually_mem inside).mono fun _ h => reference.norm_X h
    have smooth := reference.contDiffAt_X inside
    have speedSmooth := reference.contDiffAt_comp test.1 inside
    have heightCont := (smooth_axial.contDiffAt.comp base smooth).continuousAt
    have normalCont := (smooth_axial.contDiffAt.comp base (reference.contDiffAt_N inside)).continuousAt
    have weightCont := weight_continuousAt (height := axial ∘ chart) (component := axial ∘ (normal ∘ chart))
      (base := base) nonneg band heightCont normalCont
    have bandNear : ∀ᶠ coord in 𝓝 base, axial (chart coord) ∈ Ioo 0 1 := heightCont (isOpen_Ioo.mem_nhds band)
    have chartEq : (fun coord => intrinsicSquared 5 sites (forward scale) speed (chart coord)) =ᶠ[𝓝 base]
        squared (forward scale ∘ chart) (speed ∘ chart) := by
      filter_upwards [bandNear, reference.eventually_mem inside] with coord coordBand coordInside
      exact intrinsicSquared_in_chart reference coordInside reflected.1 test.1
        ((smooth_forward (reference.norm_X coordInside) coordBand).differentiableAt (by decide))
    have cylinderSmooth := (smooth_forward (scale := scale) (reference.norm_X inside) band).comp base smooth
    have cylinderInj := injective_cylinder_derivative nonneg smooth (reference.injective_fderiv inside) unitNear band
    have derivativeCont := (squared_smooth cylinderSmooth speedSmooth cylinderInj).continuousAt.congr_of_eventuallyEq chartEq
    have massCont := weightCont.mul (speedSmooth.continuousAt.pow 2)
    have energyCont := weightCont.mul ((speedSmooth.continuousAt.pow 2).add derivativeCont)
    rw [ContinuousWithinAt, ← map_chart_nhds reference.param inside, tendsto_map'_iff]
    exact massCont.prodMk energyCont
  · have zeroNear : densities =ᶠ[𝓝[sites] point] (fun _ => (0, 0)) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds active)] with site onSurface outside
      obtain ⟨speedZero, squaredZero⟩ := field_and_squared_zero_off_support (forward scale) reflected.1 onSurface outside
      simp [densities, testDensities, speedZero, squaredZero, sites]
    exact continuousWithinAt_const.congr_of_eventuallyEq zeroNear (zeroNear.self_of_nhdsWithin member)

theorem angular_test_mass_le_energy : Cartan.Spec.angular_test_mass_le_energy := by
  intro scale scaleRange surface normal compact reflected speed test
  let densities := testDensities scale (inSpace surface) normal speed
  have continuousTerms : ContinuousOn (fun site : Cartan.Sphere 6 => densities site.val) surface :=
    (continuousOn_testDensities scaleRange.1 reflected test).comp continuous_subtype_val.continuousOn
      (fun site member => ⟨site, member, rfl⟩)
  have measurableInterior : MeasurableSet (Axial.interior surface) := compact.isClosed.measurableSet.inter
    (isOpen_Ioo.preimage (smooth_axial.continuous.comp continuous_subtype_val)).measurableSet
  have subset : Axial.interior surface ⊆ surface := fun _ member => member.1
  have finite : (μH[5] : Measure (Cartan.Sphere 6)) (Axial.interior surface) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset) (compact_surface_area_lt_top compact reflected.1)).ne
  have mass : Integrable (testMassDensity scale normal speed) (interiorAreaMeasure surface) :=
    continuousTerms.fst.integrableOn_of_subset_isCompact compact measurableInterior subset finite
  have energy : Integrable (fun site : Cartan.Sphere 6 => (densities site.val).2) (interiorAreaMeasure surface) :=
    continuousTerms.snd.integrableOn_of_subset_isCompact compact measurableInterior subset finite
  refine ⟨mass, integral_mono_ae mass energy ?_⟩
  filter_upwards [ae_restrict_mem (μ := (μH[5] : Measure (Cartan.Sphere 6))) measurableInterior] with site inside
  change compactWeight scale (axial site.val) (axial (normal site.val)) * speed site.val ^ 2 ≤
    compactWeight scale (axial site.val) (axial (normal site.val)) *
      (speed site.val ^ 2 + intrinsicSquared 5 (inSpace surface) (forward scale) speed site.val)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (squared_nonneg _ _ _))
    (weight_nonneg _ scaleRange.1 inside.2)

end Cartan.Proof
