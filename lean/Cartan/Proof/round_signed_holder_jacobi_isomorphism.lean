import Cartan.Spec.round_signed_holder_jacobi_isomorphism
import Cartan.Proof.round_signed_holder_kernel_transfer
import Cartan.Lib.RoundSignedJacobiShiftedSolve

namespace Cartan.Proof

theorem round_signed_holder_jacobi_isomorphism : Cartan.Spec.round_signed_holder_jacobi_isomorphism := by
  intro dim surface normal force time signed signedForce kernel collar operator action
  exact RoundSignedJacobiShiftedSolve.isInvertible_of_trivial_kernel signed signedForce.1 action
    (round_signed_holder_kernel_transfer dim surface normal force time signed signedForce kernel collar operator action)

end Cartan.Proof
