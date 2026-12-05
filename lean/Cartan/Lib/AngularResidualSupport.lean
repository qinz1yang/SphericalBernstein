import Cartan.Lib.AngularForcingDensities
import Cartan.Lib.AngularSurfaceDensityModels

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.AngularResidualSupport

open Cartan.Round Cartan.Axial

theorem angularDensityRate_eq_zero {surface : Set (Cartan.Sphere 6)} {point : Cartan.Sphere 6}
    {speed : Space 7 → ℝ} (regular : Regular 5 (inSpace surface)) (member : point ∈ surface)
    (outside : point.val ∉ closure (Function.support speed ∩ inSpace surface))
    (scale : ℝ) (normal : Space 7 → Space 7) : angularDensityRate scale surface normal speed point = 0 := by
  let patch := patchAt 5 (inSpace surface) point.val
  let moved := fun time => AngularChartIncrement.move normal speed time ∘ patch.chart
  let increment := fun time => (weightedElement scale (moved time) patch.base -
    weightedElement scale patch.chart patch.base) / areaElement patch.chart patch.base
  have zero : increment = fun _ => 0 := funext fun time =>
    AngularSurfaceDensityModels.increment_off_support ⟨point, member, rfl⟩ regular outside normal scale time
  have rate : deriv increment 0 = angularDensityRate scale surface normal speed point := by
    dsimp only [increment]; rw [deriv_div_const, deriv_sub_const]; rfl
  rw [← rate, zero]; simp

theorem interiorAreaMeasure_ae (surface : Set (Cartan.Sphere 6)) (compact : IsCompact surface) :
    ∀ᵐ point ∂interiorAreaMeasure surface, point ∈ Axial.interior surface := by
  apply ae_restrict_mem
  exact compact.isClosed.measurableSet.inter (isOpen_Ioo.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).continuous.comp continuous_subtype_val)).measurableSet

theorem support_compact {surface : Set (Cartan.Sphere 6)} (compact : IsCompact surface)
    (speed : Space 7 → ℝ) : IsCompact (closure (Function.support speed ∩ inSpace surface)) := by
  have imageCompact : IsCompact (inSpace surface) := compact.image continuous_subtype_val
  exact imageCompact.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right imageCompact.isClosed)

end Cartan.AngularResidualSupport
