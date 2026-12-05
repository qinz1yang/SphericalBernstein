import Cartan.Spec.physical_slab_graph_profile_integral
import Cartan.Spec.positive_regular_meridian_area_formula
import Cartan.Spec.rectangular_meridian_hausdorff_mass
import Cartan.Spec.meridian_profile_from_rectangle_masses
import Cartan.Spec.round_meridian_chamber_calibration_data
import Cartan.Spec.round_meridian_positive_half_mass
import Cartan.Spec.physical_slab_weighted_half_reduction
import Cartan.Proof.physical_short_displaced_meridian_regular
import Cartan.Proof.physical_short_positive_orbit_identification
import Cartan.Proof.physical_displaced_density_integrable_on_chamber

namespace Cartan.Glue

open FoldedEndpointOrbits PhysicalChordGauge PhysicalDistanceHomotopy

theorem physical_slab_graph_profile_integral :
    Cartan.Spec.positive_regular_meridian_area_formula →
    Cartan.Spec.rectangular_meridian_hausdorff_mass →
    Cartan.Spec.meridian_profile_from_rectangle_masses →
    Cartan.Spec.round_meridian_chamber_calibration_data →
    Cartan.Spec.round_meridian_positive_half_mass →
    Cartan.Spec.physical_slab_weighted_half_reduction →
    Cartan.Spec.physical_slab_graph_profile_integral := by
  intro areaLaw localize integrate roundData roundMass reduceHalf
  intro dim center normal height row tube bounds signed short
  dsimp only
  intro charts nullFaces weight profile weightCont reads
  obtain ⟨factor, factorPos, areaEq⟩ := areaLaw dim row
  let reference := Function.curry PhysicalChamberOrbitChords.reference
  obtain ⟨refReg, refSep, refFinite, refIntegral⟩ := roundData dim row
  have referenceEq := areaEq reference refReg refSep refFinite
  have referenceMass := roundMass dim row
  change (2 / (PatchHausdorffArea.normalization (dim + 4) : ℝ)) *
    (area (positiveSamples dim reference)).toReal = _ at referenceMass
  rw [referenceEq, ← mul_assoc, refIntegral] at referenceMass
  have calibrated : (2 / (PatchHausdorffArea.normalization (dim + 4) : ℝ)) * factor =
      PhysicalChamberForms.calibration dim := by
    rcases row with rfl | rfl <;>
      norm_num [PhysicalChamberForms.calibration] at referenceMass ⊢ <;> linarith only [referenceMass]
  let meridian := displacedSection dim center height
  have regular := Proof.physical_short_displaced_meridian_regular dim center normal row tube bounds
    height signed short
  have separate := (Proof.physical_short_positive_orbit_identification dim center normal row tube
    height signed short).2
  have finite := Proof.physical_displaced_density_integrable_on_chamber dim center normal row tube
    bounds height signed.regular
  have rectangles := localize dim factor factorPos areaEq meridian regular separate finite
  obtain ⟨contained, twice⟩ := reduceHalf dim center normal height row tube signed short charts nullFaces
  obtain ⟨bound, bounded⟩ := charts.1.exists_bound_of_continuousOn weightCont
  have halfEq := integrate dim factor meridian (by omega) factorPos regular separate finite rectangles
    weight profile (weightCont.mono contained) ⟨bound, fun point member => bounded point (contained member)⟩ reads
  rw [twice weight profile weightCont reads, halfEq, ← mul_assoc, calibrated]

end Cartan.Glue
