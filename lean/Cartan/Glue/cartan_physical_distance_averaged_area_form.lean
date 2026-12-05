import Cartan.Spec.cartan_physical_distance_averaged_area_form
import Cartan.Spec.parallel_area_radial_first_derivative
import Cartan.Spec.physical_radial_area_chamber_integrability
import Cartan.Spec.physical_radial_area_bilinear_realization
import Cartan.Spec.physical_radial_area_diagonal_comparison
import Cartan.Spec.physical_radial_area_first_variations
import Cartan.Spec.physical_chamber_trace_load_dual_bound

namespace Cartan.Glue

theorem cartan_physical_distance_averaged_area_form :
    Cartan.Spec.parallel_area_radial_first_derivative →
    Cartan.Spec.physical_radial_area_chamber_integrability →
    Cartan.Spec.physical_radial_area_bilinear_realization →
    Cartan.Spec.physical_radial_area_diagonal_comparison →
    Cartan.Spec.physical_radial_area_first_variations →
    Cartan.Spec.physical_chamber_trace_load_dual_bound →
    Cartan.Spec.cartan_physical_distance_averaged_area_form := by
  intro fiber regular realize diagonal variation trace k center normal dimension tube bounds
    model agrees estimates time height solves gate
  obtain ⟨bounded, integrable⟩ := regular k center normal dimension tube bounds model agrees height gate
  obtain ⟨form, evaluate, symmetric⟩ :=
    realize k center normal dimension tube bounds model agrees height gate integrable
  refine ⟨form, symmetric, ?_, ?_⟩
  · intro test
    rw [evaluate]
    exact diagonal k center normal dimension tube bounds model agrees estimates height gate test
      (bounded test) (integrable test test)
  · intro test
    obtain ⟨atZero, atHeight⟩ := variation fiber k center normal dimension tube bounds model agrees
      height gate bounded test (integrable height test)
    have equation := (solves.2 test.val test.property).deriv
    change PhysicalDistanceHomotopy.firstArea k center height.val test.val = _ at equation
    rw [atZero] at equation
    have row : form height test = (time : ℝ) * PhysicalDistanceMassForms.traceLoad test := by
      rw [evaluate]
      linear_combination equation - atHeight
    refine ⟨row, ?_⟩
    rw [row, abs_mul, abs_of_nonneg time.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) time.property.2).trans
      (trace k center normal dimension tube bounds test)

end Cartan.Glue
