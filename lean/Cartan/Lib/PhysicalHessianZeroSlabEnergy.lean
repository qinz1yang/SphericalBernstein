import Cartan.Spec.physical_distance_chart_energy_and_mass_tests
import Cartan.Spec.physical_slab_graph_profile_integral
import Cartan.Proof.physical_slab_graph_principal_faces
import Cartan.Proof.physical_slab_graph_closed_charts
import Cartan.Proof.physical_chamber_tangential_test_density
import Cartan.Proof.physical_intrinsic_energy_atlas_bounds
import Cartan.Proof.physical_trace_mass_bounded_load
import Cartan.Proof.physical_trace_mass_separates
import Cartan.Lib.PhysicalAreaChamberJets

noncomputable section

open MeasureTheory Set

namespace Cartan.PhysicalHessianZeroSlabEnergy

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore PhysicalChordGauge
open PhysicalCenterHausdorffEnergy PhysicalGraphChamberProfile

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem graph_zero (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)) :
    graphSet dim center normal 0 = centerSet dim center := by
  have graph : Round.graph (PhysicalSignedTube.surface dim center) normal 0 = PhysicalSignedTube.surface dim center := by
    ext point
    simp [Round.graph, Round.normalPoint, Round.inSpace]
  exact congrArg Round.inSpace graph

theorem meridian_zero (dim : ℕ) (center : PhysicalCenter) : displacedSection dim center 0 = physicalPoint center := by
  funext beta label
  simp [displacedSection, sectionHeight, Round.normalPoint]

theorem even_profile [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal) (field : Height dim)
    (rotated : ∀ rot orth point, point ∈ centerSet dim center → field (act rot orth point) = field point)
    (even : ∀ point ∈ centerSet dim center, field (reflection dim point) = field point) :
    HasProfile dim (physicalPoint center) field (sectionHeight dim center field) := by
  intro beta label inside
  have member : Polar.sectionPoint dim (physicalPoint center beta label) ∈ centerSet dim center :=
    PhysicalAreaChamberJets.section_member tube ⟨(beta, label), inside⟩
  rintro _ ⟨rot, orth, rfl | rfl⟩
  · exact rotated rot orth _ member
  · have hit : act rot orth (Polar.sectionPoint dim (physicalPoint center beta label)) ∈ centerSet dim center := by
      change _ ∈ Subtype.val '' PhysicalSignedTube.surface dim center
      rw [← tube.invariantImage rot orth]
      exact mem_image_of_mem _ member
    exact (even _ hit).trans (rotated rot orth _ member)

theorem center_energy (law : Spec.physical_slab_graph_profile_integral) (small : dim = 4 ∨ dim = 6)
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : PhysicalChamberForms.ChamberBounds dim center)
    (test : Test dim center) : energySq test = (PatchHausdorffArea.normalization (dim + 4) : ℝ)⁻¹ *
      centerIntegral dim center (testDensity test) := by
  let : NeZero dim := ⟨by omega⟩
  have signed : SignedC2 dim center 0 := ⟨contDiff_const, by simp, by simp⟩
  have short (point : Vec (dim + 6)) (_member : point ∈ centerSet dim center) : |(0 : Height dim) point| < 1 / 1024 := by norm_num
  have charts := Proof.physical_slab_graph_closed_charts dim center normal 0 small tube signed.regular short
  have faces := (Proof.physical_slab_graph_principal_faces dim center normal 0 small tube signed short).2
  obtain ⟨regular, rotated, even, energy⟩ := Proof.physical_chamber_tangential_test_density dim center normal small tube bounds test
  have result := law dim center normal 0 small tube bounds signed short charts faces
  rw [graph_zero, meridian_zero] at result
  have integral := result (testDensity test) (sectionHeight dim center (testDensity test)) regular
    (even_profile tube _ rotated even)
  have rank : 2 * halfDim dim = dim + 4 := by rcases small with rfl | rfl <;> decide
  rw [areaMeasure, rank, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at integral
  exact energy.trans integral.symm

theorem from_profile_integral (law : Spec.physical_slab_graph_profile_integral) :
    Spec.physical_distance_chart_energy_and_mass_tests := by
  intro dim center normal small tube bounds atlas target
  constructor
  · let factor : ℝ := (PatchHausdorffArea.normalization (dim + 4) : ℝ)⁻¹
    have positive : 0 < factor := inv_pos.mpr (PatchHausdorffArea.normalization_pos _)
    apply Proof.physical_intrinsic_energy_atlas_bounds dim center atlas factor factor positive positive
    intro test
    exact ⟨(center_energy law small tube bounds test).ge, (center_energy law small tube bounds test).le⟩
  · obtain ⟨load, agrees, nonneg, bound⟩ := Proof.physical_trace_mass_bounded_load dim center normal small tube bounds target
    refine ⟨load, ?_, fun value => ⟨_, nonneg value, bound value⟩, agrees⟩
    intro first second equal
    apply sub_eq_zero.mp
    apply target.faithful
    apply Proof.physical_trace_mass_separates dim center normal small tube bounds
    · obtain ⟨_, _, control⟩ := target.extensionBound
      exact (control _).regular.continuousOn.mono (subset_univ _)
    · exact target.signed _
    · intro test
      have zero : load (first - second) = 0 := by rw [map_sub, equal, sub_self]
      exact (agrees (first - second) _ (fun _ _ => rfl) test).symm.trans (by simp [zero])

end Cartan.PhysicalHessianZeroSlabEnergy
