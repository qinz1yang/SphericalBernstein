import Cartan.Spec.folded_prescribed_contact_density_identity
import Cartan.Lib.FoldedPrescribedIncrementBalance
import Cartan.Lib.FoldedSmoothRowContactEuler
import Cartan.Lib.FoldedSmoothRowParallelWeight

namespace Cartan.Proof

open Folded SharpContinuation FoldedContactNormalVariation

theorem folded_prescribed_contact_density_identity : Cartan.Spec.folded_prescribed_contact_density_identity := by
  intro moving dim dimension param tube rows regular sectionMap buffer force time map height solution gate
    logq label inside axis unit
  have valid : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  apply FoldedPrescribedIncrementBalance.abs_increment_of_orientation dimension tube buffer solution inside unit
    (orientation := 1) (by norm_num)
  intro field member
  have data : ChamberSmooth field ∧ |field logq label| ≤ 1 / 2 ^ 23 := by
    rcases member with same | singleton
    · subst field
      exact ⟨solution.smoothHeight, gate.1 logq label valid⟩
    · have same : field = 0 := Set.mem_singleton_iff.mp singleton
      subst field
      exact ⟨contDiff_const.contDiffOn, by norm_num⟩
  have euler := FoldedSmoothRowContactEuler.euler_smooth_rows moving dim dimension tube rows regular buffer
    field data.1 logq label inside data.2
  have speed := FoldedSmoothRowParallelWeight.signed_density_eq_weight positive tube regular buffer logq label
    inside field data.1 data.2
  change contactTrace (sectionSlice sectionMap) param field logq label = 1 * _
  rw [one_mul]
  exact euler.trans (congrArg (· * graphTrace dim sectionMap field logq label) speed)

end Cartan.Proof
