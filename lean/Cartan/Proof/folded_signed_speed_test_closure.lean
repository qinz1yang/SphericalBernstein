import Cartan.Spec.folded_signed_speed_test_closure
import Cartan.Lib.FoldedTestClosureLimits

open Filter Set
open scoped Topology

namespace Cartan.Proof

open Folded SharpContinuation FoldedEnergyTesting FoldedTestClosureMasks FoldedTestClosureLimits

theorem folded_signed_speed_test_closure : Cartan.Spec.folded_signed_speed_test_closure := by
  intro moving dim dimension param tube cylinder
  obtain ⟨positive,small⟩ := FoldedBracketingCoefficients.parameters dimension
  obtain ⟨cutoff,hc,properties⟩ := (FoldedBracketingCoefficients.fine dimension tube cylinder).and
    (FoldedTestClosureGeometry.prepared dimension tube)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready sectionMap speed smooth cont odd jet epsilon he
  obtain ⟨geometry,regular⟩ := properties rows force ready
  obtain ⟨ri,radialError⟩ := ((radial_limit positive small geometry smooth jet).eventually
    (gt_mem_nhds (sq_pos_of_pos he))).exists
  obtain ⟨ai,errorBound⟩ := ((angular_limit positive small geometry regular smooth jet cont odd ri).eventually
    (gt_mem_nhds radialError)).exists
  let test : chamberTests := ⟨_,trunc_test smooth ri ai⟩
  refine ⟨test, ?_⟩
  exact (Real.sqrt_lt' he).2 errorBound

end Cartan.Proof
