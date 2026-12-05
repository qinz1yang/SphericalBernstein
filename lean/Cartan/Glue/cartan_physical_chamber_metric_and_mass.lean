import Cartan.Spec.cartan_physical_chamber_metric_and_mass
import Cartan.Spec.cartan_physical_chamber_chord_distortion
import Cartan.Spec.cartan_physical_chamber_section_two_jet
import Cartan.Spec.cartan_physical_meridian_gram_distortion
import Cartan.Spec.cartan_physical_orbit_density_distortion
import Cartan.Spec.cartan_chamber_regular_coefficients_of_section
import Cartan.Spec.cartan_physical_chamber_real_moments

namespace Cartan.Glue

theorem cartan_physical_chamber_metric_and_mass :
    Cartan.Spec.cartan_physical_chamber_chord_distortion →
    Cartan.Spec.cartan_physical_chamber_section_two_jet →
    Cartan.Spec.cartan_physical_meridian_gram_distortion →
    Cartan.Spec.cartan_physical_orbit_density_distortion →
    Cartan.Spec.cartan_chamber_regular_coefficients_of_section →
    Cartan.Spec.cartan_physical_chamber_real_moments →
    Cartan.Spec.cartan_physical_chamber_metric_and_mass := by
  intro chords sectionJet gram orbit coefficients moments dim center normal small _ tube graph _ mass
  have dimTwo : 2 ≤ dim := by omega
  have dimPos : 0 < dim := by omega
  obtain ⟨lower, upper, lowerPos, upperPos, control⟩ := chords dim center normal tube
  obtain ⟨smooth, unit⟩ := sectionJet dim center normal dimPos tube
  have meridian := gram dim center lower upper dimPos lowerPos upperPos control
    (smooth.differentiableOn (by decide))
  have density := fun beta label inside => orbit dim center lower upper dimPos lowerPos upperPos
    control beta label inside (meridian beta label inside).2.1 (meridian beta label inside).2.2.1
  obtain ⟨regular, potentialLower⟩ := coefficients dim (Cartan.physicalPoint center) dimTwo smooth unit
    (fun beta label inside => ⟨(meridian beta label inside).1,
      lt_of_lt_of_le (mul_pos (pow_pos lowerPos _) (density beta label inside).1)
        (density beta label inside).2.1⟩)
  obtain ⟨volume, traceSquare⟩ := moments dim center mass
  refine ⟨regular, ?_, ?_, volume, traceSquare⟩
  · refine ⟨min (lower ^ (dim + 4)) (upper ^ 2)⁻¹, max (upper ^ (dim + 4)) (lower ^ 2)⁻¹,
      lt_min (pow_pos lowerPos _) (inv_pos.mpr (pow_pos upperPos _)),
      lt_of_lt_of_le (pow_pos upperPos _) (le_max_left _ _), ?_⟩
    intro beta label inside
    obtain ⟨sourcePos, densityLower, densityUpper⟩ := density beta label inside
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) sourcePos.le).trans densityLower,
      densityUpper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) sourcePos.le), ?_⟩
    intro jet
    have squareNonneg : 0 ≤ jet 0 ^ 2 + (jet 1 / Real.sin beta) ^ 2 := by positivity
    obtain ⟨jetLower, jetUpper⟩ := (meridian beta label inside).2.2.2 jet
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) squareNonneg).trans jetLower,
      jetUpper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) squareNonneg)⟩
  · intro beta label inside
    obtain ⟨_, _, potentialUpper, traceBound⟩ := graph beta label inside
    exact ⟨potentialLower beta label inside, potentialUpper.le, traceBound⟩

end Cartan.Glue
