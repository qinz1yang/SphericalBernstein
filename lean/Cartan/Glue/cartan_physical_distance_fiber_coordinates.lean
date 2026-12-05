import Cartan.Spec.cartan_physical_distance_fiber_coordinates
import Cartan.Spec.cartan_fiber_regular_section
import Cartan.Spec.cartan_fiber_principal_meridian
import Cartan.Spec.cartan_fiber_displaced_gram
import Cartan.Spec.cartan_fiber_rank_one
import Cartan.Spec.cartan_fiber_graph_factors

namespace Cartan.Glue

theorem cartan_physical_distance_fiber_coordinates :
    Cartan.Spec.cartan_fiber_regular_section →
    Cartan.Spec.cartan_fiber_principal_meridian →
    Cartan.Spec.cartan_fiber_displaced_gram →
    Cartan.Spec.cartan_fiber_rank_one →
    Cartan.Spec.cartan_fiber_graph_factors →
    Cartan.Spec.cartan_physical_distance_fiber_coordinates := by
  classical
  intro regular principal displaced rankOne factors dim center normal dimCases tube bounds
  have sectionAt := regular dim center normal dimCases tube bounds
  have frameExists (beta label : ℝ) (inside : Cartan.interior beta label) :=
    principal dim center beta label dimCases (sectionAt beta label inside)
  let frame (beta label : ℝ) (inside : Cartan.interior beta label) :=
    Classical.choose (frameExists beta label inside)
  let model : Cartan.PhysicalDistanceMassForms.FiberModel dim :=
    ⟨fun beta label => if inside : Cartan.interior beta label then
        (frame beta label inside).fullCurv dim else 0,
      fun beta label => if inside : Cartan.interior beta label then
        (frame beta label inside).liftSlope dim else 0⟩
  refine ⟨model, ?_⟩
  intro beta label inside
  obtain ⟨potential, trace, slope⟩ := Classical.choose_spec (frameExists beta label inside)
  have graph := displaced dim center beta label inside (sectionAt beta label inside)
    (frame beta label inside)
  have formulas := factors rankOne dim center beta label dimCases bounds inside
    (sectionAt beta label inside) (frame beta label inside)
  simpa only [model, Cartan.PhysicalDistanceMassForms.FiberModel.jet, dif_pos inside] using
    (show _ ∧ _ ∧ _ ∧ ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center,
      |Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta label| ≤ 1 / 100000 →
      _ from ⟨potential, trace, slope, fun height short =>
        formulas height potential short (graph height)⟩)

end Cartan.Glue
