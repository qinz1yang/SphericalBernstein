import Cartan.Spec.physical_short_graph_reflection_doubling
import Cartan.Spec.physical_short_positive_orbit_identification
import Cartan.Spec.physical_slab_graph_principal_faces
import Cartan.Spec.physical_principal_orbit_sphere_pullback
import Cartan.Spec.physical_positive_graph_borel
import Cartan.Spec.physical_short_graph_opposite_halves_disjoint
import Cartan.Spec.physical_chord_principal_spherical_mass

namespace Cartan.Glue

open Set MeasureTheory

theorem physical_short_graph_reflection_doubling :
    Cartan.Spec.physical_short_positive_orbit_identification →
    Cartan.Spec.physical_slab_graph_principal_faces →
    Cartan.Spec.physical_principal_orbit_sphere_pullback →
    Cartan.Spec.physical_positive_graph_borel →
    Cartan.Spec.physical_short_graph_opposite_halves_disjoint →
    Cartan.Spec.physical_chord_principal_spherical_mass →
    Cartan.Spec.physical_short_graph_reflection_doubling := by
  intro identify faces pullback borel separate transfer k center normal row tube height signed short
  let full := Round.graph (PhysicalSignedTube.surface k center) normal height
  let half := Round.graph (FoldedEndpointOrbits.positiveSamples k (physicalPoint center)) normal height
  let meridian := PhysicalDistanceHomotopy.displacedSection k center height
  let principal := PhysicalGraphChamberProfile.principalSet k meridian
  have positive : 0 < k := by omega
  have half_eq : half = FoldedEndpointOrbits.positiveSamples k meridian :=
    (identify k center normal row tube height signed short).1
  have halves : (Subtype.val : Sphere (k + 5) → Vec (k + 6)) ⁻¹' principal = half ∪ sigma '' half := by
    calc
      _ = FoldedEndpointOrbits.signedSamples k meridian := pullback k positive meridian
      _ = _ := by simp only [FoldedEndpointOrbits.signedSamples, half_eq]
  have faceFacts := faces k center normal height row tube signed short
  have dense : closure principal = Round.inSpace full := faceFacts.1
  have contained : principal ⊆ Round.inSpace full := dense ▸ subset_closure
  have exponent : 2 * PhysicalChordGauge.halfDim k = k + 4 := by
    rcases row with rfl | rfl <;> decide
  have measurable : MeasurableSet half := borel k positive center normal tube height signed.regular.continuous
  have disjoint : Disjoint half (sigma '' half) := separate k positive center normal tube height short
  have isometry : Isometry (@sigma k) := fun left right => (reflection k).isometry left.val right.val
  have reflectedMass : area (sigma '' half) = area half :=
    isometry.hausdorffMeasure_image (Or.inl (show 0 ≤ (k : ℝ) + 4 by positivity)) half
  calc
    area full = area ((Subtype.val : Sphere (k + 5) → Vec (k + 6)) ⁻¹' principal) :=
      transfer k (PhysicalChordGauge.halfDim k) full principal exponent contained faceFacts.2
    _ = area (half ∪ sigma '' half) := by rw [halves]
    _ = area half + area (sigma '' half) := measure_union' disjoint measurable
    _ = 2 * area half := by rw [reflectedMass, two_mul]

end Cartan.Glue
