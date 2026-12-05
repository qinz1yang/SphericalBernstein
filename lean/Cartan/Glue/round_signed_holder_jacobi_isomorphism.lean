import Cartan.Spec.round_signed_holder_kernel_transfer
import Cartan.Spec.round_signed_holder_fredholm_inverse
import Cartan.Spec.round_signed_holder_jacobi_isomorphism

namespace Cartan.Glue

theorem round_signed_holder_jacobi_isomorphism :
    Cartan.Spec.round_signed_holder_kernel_transfer →
    Cartan.Spec.round_signed_holder_fredholm_inverse →
    Cartan.Spec.round_signed_holder_jacobi_isomorphism := by
  intro kernelTransfer fredholmInverse dim surface normal force time signed signedForce kernel collar operator action
  exact fredholmInverse dim surface normal force time signed signedForce collar operator action
    (kernelTransfer dim surface normal force time signed signedForce kernel collar operator action)

end Cartan.Glue
