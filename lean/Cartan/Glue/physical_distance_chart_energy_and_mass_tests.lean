import Cartan.Spec.physical_distance_chart_energy_and_mass_tests
import Cartan.Spec.cartan_equator_folded_weyl_integral
import Cartan.Spec.physical_center_even_integral_comparison
import Cartan.Spec.physical_chamber_tangential_test_density
import Cartan.Spec.physical_intrinsic_energy_atlas_bounds
import Cartan.Spec.physical_trace_mass_bounded_load
import Cartan.Spec.physical_trace_mass_separates

namespace Cartan.Glue

open Cartan.PhysicalCenterHausdorffEnergy Cartan.PhysicalDistanceSchauder

theorem physical_distance_chart_energy_and_mass_tests :
    Cartan.Spec.cartan_equator_folded_weyl_integral →
    Cartan.Spec.physical_center_even_integral_comparison →
    Cartan.Spec.physical_chamber_tangential_test_density →
    Cartan.Spec.physical_intrinsic_energy_atlas_bounds →
    Cartan.Spec.physical_trace_mass_bounded_load →
    Cartan.Spec.physical_trace_mass_separates →
    Cartan.Spec.physical_distance_chart_energy_and_mass_tests := by
  intro weyl compare density charts loads separates dim center normal sizes tube bounds atlas target
  constructor
  · obtain ⟨lower, upper, lowerPos, upperPos, compareField⟩ := compare weyl dim center normal sizes tube bounds
    apply charts dim center atlas lower upper lowerPos upperPos
    intro test
    obtain ⟨regular, rotated, reflected, energy⟩ := density dim center normal sizes tube bounds test
    rw [energy]
    exact compareField (testDensity test) regular
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) rotated reflected
  · obtain ⟨load, agrees, massNonneg, bound⟩ := loads dim center normal sizes tube bounds target
    refine ⟨load, ?_, fun value => ⟨massPair dim center (target.rep value) (target.rep value),
      massNonneg value, bound value⟩, agrees⟩
    intro first second sameLoad
    apply sub_eq_zero.mp
    apply target.faithful
    apply separates dim center normal sizes tube bounds
    · obtain ⟨_, _, control⟩ := target.extensionBound
      exact (control _).regular.continuousOn.mono (Set.subset_univ _)
    · exact target.signed _
    · intro test
      have zero : load (first - second) = 0 := by rw [map_sub, sameLoad, sub_self]
      exact (agrees (first - second) _ (fun _ _ => rfl) test).symm.trans (by simp [zero])

end Cartan.Glue
