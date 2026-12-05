import Cartan.Spec.physical_euler_mass_detects_solutions
import Cartan.Proof.physical_trace_mass_separates

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder

theorem physical_euler_mass_detects_solutions : Cartan.Spec.physical_euler_mass_detects_solutions := by
  intro dim center normal dimension tube bounds target time height value signed represented
  constructor
  · rintro rfl
    refine ⟨signed, fun test admissible => ?_⟩
    simpa [massPair, sectionHeight, chamberIntegral] using represented test admissible
  · intro solution
    obtain ⟨_, _, control⟩ := target.extensionBound
    apply target.faithful value
    apply physical_trace_mass_separates dim center normal dimension tube bounds (target.rep value)
      (contDiffOn_univ.mp (control value).regular).continuous.continuousOn (target.signed value)
    intro test
    have equal := (represented test.val test.property).unique (solution.2 test.val test.property)
    linarith only [equal]

end Cartan.Proof
