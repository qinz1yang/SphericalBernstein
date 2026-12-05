import Cartan.Spec.physical_open_tube_signed_line
import Cartan.Lib.SchauderShortGraphMass

namespace Cartan.Proof

theorem physical_open_tube_signed_line : Cartan.Spec.physical_open_tube_signed_line := by
  intro dim center normal tube height test heightSigned heightShort testSigned
  refine (SchauderShortGraphMass.small_line tube heightSigned.regular.continuous
    testSigned.regular.continuous heightShort).mono ?_
  intro step stepShort
  refine ⟨⟨heightSigned.regular.add (testSigned.regular.const_smul step), ?_, ?_⟩, stepShort⟩
  · intro rotation orthogonal point pointMem
    simp only [Pi.add_apply, Pi.smul_apply, heightSigned.rotated rotation orthogonal point pointMem,
      testSigned.rotated rotation orthogonal point pointMem]
  · intro point pointMem
    change height (reflection dim point) + step * test (reflection dim point) =
      -(height point + step * test point)
    rw [heightSigned.reflected point pointMem, testSigned.reflected point pointMem]
    ring

end Cartan.Proof
