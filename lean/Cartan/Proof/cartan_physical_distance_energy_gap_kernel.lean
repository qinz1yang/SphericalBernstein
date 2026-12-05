import Cartan.Spec.cartan_physical_distance_energy_gap_kernel
import Cartan.Lib.PhysicalMixedGraphAreaRate
import Cartan.Lib.PhysicalSignedTestExtension

namespace Cartan.Proof

theorem cartan_physical_distance_energy_gap_kernel : Cartan.Spec.cartan_physical_distance_energy_gap_kernel := by
  intro dim center normal small tube bounds cap trial height signed gate
  letI : NeZero dim := ⟨by omega⟩
  apply PhysicalMixedGraphAreaRate.kernel_of_test_realization small tube bounds _ cap trial height signed gate
  intro test
  obtain ⟨field, agrees⟩ := PhysicalSignedTestExtension.lift_test tube test
  refine ⟨field, ?_⟩
  funext point
  by_cases member : point ∈ PhysicalChamberForms.chamber
  · exact ((PhysicalSignedChamberIndex.restrict_germ field member).self_of_nhds).trans (agrees member)
  · exact (Set.indicator_of_notMem member _).trans (image_eq_zero_of_notMem_tsupport
      (fun h => member ((PhysicalFaceCoordinates.test_regular test).2 h))).symm

end Cartan.Proof
