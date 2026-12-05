import Cartan.Spec.angular_area_differentiate_density
import Cartan.Lib.AngularSurfaceDensityModels
import Cartan.Lib.CompactIntegralLocalModels
import Cartan.Lib.CompactRoundPatchMeasure

noncomputable section

open Set Filter MeasureTheory Topology

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AngularChartIncrement Cartan.AngularPatchDescent
open Cartan.AngularSurfaceDensityModels Cartan.CompactIntegralLocalModels

theorem angular_area_differentiate_density : Cartan.Spec.angular_area_differentiate_density := by
  intro scale scale_range surface normal compact reflected speed test
  let population := interiorAreaMeasure surface
  let measure := population.comap (Subtype.val : surface → Cartan.Sphere 6)
  let dens := density scale surface normal speed
  have measurableSurface := compact.measurableSet
  have subset : Axial.interior surface ⊆ surface := fun _ hp => hp.1
  have surfaceFinite : (μH[5] : Measure (Cartan.Sphere 6)) surface < ⊤ :=
    Cartan.CompactRoundPatchMeasure.surface_measure_lt_top (dim := 5) compact reflected.1 reflected.2.1
  let : IsFiniteMeasure population := ⟨by
    change ((μH[5] : Measure (Cartan.Sphere 6)).restrict (Axial.interior surface)) univ < ⊤
    rw [Measure.restrict_apply_univ]; exact (measure_mono subset).trans_lt surfaceFinite⟩
  let : IsFiniteMeasure measure := inferInstanceAs (IsFiniteMeasure (population.comap _))
  let : CompactSpace surface := isCompact_iff_compactSpace.mp compact
  have main := hasDerivAt_integral_of_local_models (Coord := Space 7) (atTime := 0) (density := dens)
    (measure := measure) (fun point => by
      obtain ⟨field, smooth, agree⟩ := density_local_model reflected test scale_range.1 point
      exact ⟨position, field, continuous_subtype_val.comp continuous_subtype_val, smooth, agree⟩)
  have restrictPopulation : population.restrict surface = population := by
    change ((μH[5] : Measure (Cartan.Sphere 6)).restrict (Axial.interior surface)).restrict surface = _
    rw [Measure.restrict_restrict measurableSurface, inter_eq_right.mpr subset]; rfl
  have area (time : ℝ) : (∫ point : surface, dens (time, point) ∂measure) =
      angularAreaChange scale surface normal speed time := by
    let value := fun p : Cartan.Sphere 6 => chosenIncrement scale (move normal speed time) (inSpace surface) p.val
    change (∫ point : surface, value point.val ∂(population.comap Subtype.val)) = _
    rw [integral_subtype_comap measurableSurface value, restrictPopulation]; rfl
  have slopes : (fun point : surface => CompactIntegralLocalModels.timeRate dens (0, point)) =
      fun point => angularDensityRate scale surface normal speed point.val := by
    funext point
    let patch := Round.patchAt 5 (inSpace surface) point.val.val
    let moved := fun time : ℝ => move normal speed time ∘ patch.chart
    change deriv (fun time => (weightedElement scale (moved time) patch.base -
      weightedElement scale patch.chart patch.base) / areaElement patch.chart patch.base) 0 = _
    rw [deriv_div_const, deriv_sub_const]; rfl
  simpa only [area, slopes, measure, integral_subtype_comap measurableSurface, restrictPopulation] using main

end Cartan.Proof
