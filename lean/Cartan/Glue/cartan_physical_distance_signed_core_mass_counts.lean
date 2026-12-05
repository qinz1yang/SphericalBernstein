import Cartan.Spec.cartan_physical_distance_signed_core_mass_counts
import Cartan.Spec.cartan_signed_mass_pair_linear_nonneg
import Cartan.Spec.cartan_signed_section_jet_seam_bounds
import Cartan.Spec.cartan_signed_section_weighted_core_approx
import Cartan.Spec.cartan_signed_mass_upper_count_from_core
import Cartan.Spec.cartan_signed_mass_lower_count_from_extension

namespace Cartan.Glue

theorem cartan_physical_distance_signed_core_mass_counts :
    Cartan.Spec.cartan_signed_mass_pair_linear_nonneg →
    Cartan.Spec.cartan_signed_section_jet_seam_bounds →
    Cartan.Spec.cartan_signed_section_weighted_core_approx →
    Cartan.Spec.cartan_signed_mass_upper_count_from_core →
    Cartan.Spec.cartan_signed_mass_lower_count_from_extension →
    Cartan.Spec.cartan_physical_distance_signed_core_mass_counts := by
  intro massExists sectionBounds coreApprox upperTransfer lowerTransfer
  intro dim center normal small tube bounds upperCount lowerCount
  obtain ⟨mass, mass_eq, mass_nonneg⟩ := massExists dim center normal small tube bounds
  refine ⟨mass, mass_eq, mass_nonneg, ?_, ?_⟩
  · simpa only [mass_eq] using
      upperTransfer sectionBounds coreApprox dim center normal small tube bounds upperCount
  · simpa only [mass_eq] using lowerTransfer dim center normal small tube bounds lowerCount

end Cartan.Glue
