import Cartan.Spec.meridian_profile_from_rectangle_masses
import Cartan.Lib.ChamberRectangleDetermination
import Cartan.Lib.ChamberScaledDensity
import Cartan.Lib.MeridianOrbitSiteProjection
import Cartan.Lib.MeridianPositiveWeightProfile
import Cartan.Lib.MeridianAngularMass

noncomputable section

open MeasureTheory Set

namespace Cartan.Proof

open FoldedEndpointOrbits PhysicalChamberForms PhysicalAreaChamberMeasure
open MeridianProfileLocalization MeridianOrbitSiteProjection MeridianPositiveWeightProfile ChamberScaledDensity

theorem meridian_profile_from_rectangle_masses : Cartan.Spec.meridian_profile_from_rectangle_masses := by
  intro dim factor meridian dimensional scale reg distinct finite rectangles weight profile
  dsimp only
  intro continuous bounded reads
  let : NeZero dim := ⟨dimensional.ne'⟩
  let field := fun site : ℝ × ℝ => (physicalGeometry dim meridian site.1 site.2).density
  have nonneg (site : ℝ × ℝ) (member : site ∈ chamber) : 0 ≤ field site :=
    (MeridianAngularMass.density_positive reg member).le
  let := scaledMeasure_finite scale.le nonneg finite
  have law : scaledMeasure factor field = Measure.map siteOf (halfMeasure dim meridian) := by
    apply ChamberRectangleDetermination.measure_ext
    intro betaLo betaHi labelLo labelHi beta label rect inside
    rw [scaledMeasure_apply scale.le nonneg finite (measurableSet_Ioo.prod measurableSet_Ioo) inside,
      map_site_rect reg distinct (measurableSet_Ioo.prod measurableSet_Ioo) inside]
    exact (rectangles betaLo betaHi labelLo labelHi beta label inside).symm
  obtain ⟨contProfile, boundProfile⟩ := profile_regular reg reads continuous bounded
  have posMeas : MeasurableSet (positiveSamples dim meridian) := patch_chamber ▸
    patch_measurable reg distinct chamber_measurable Subset.rfl
  calc
    halfIntegral dim meridian weight =
        ∫ point : positiveSamples dim meridian, weight point.val.val ∂halfMeasure dim meridian :=
      (integral_subtype_comap posMeas (fun point => weight point.val)).symm
    _ = ∫ point, restrictField profile (siteOf point) ∂halfMeasure dim meridian := by
      apply integral_congr_ae
      exact ae_of_all _ fun point => orbit_value reads (siteOf point) (mem_site_orbit point)
    _ = ∫ site, restrictField profile site ∂Measure.map siteOf (halfMeasure dim meridian) :=
      (integral_map (site_measurable reg distinct).aemeasurable contProfile.measurable.aestronglyMeasurable).symm
    _ = _ := by
      rw [← law]
      exact integral_profile scale.le nonneg finite profile contProfile.measurable boundProfile

end Cartan.Proof
