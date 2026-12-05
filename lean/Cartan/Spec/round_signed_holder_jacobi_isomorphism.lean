import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- Trivial smooth signed kernel makes the forced Jacobi operator a bounded isomorphism between the signed Hölder spaces of orders two and zero on the compact hypersurface. -/
def round_signed_holder_jacobi_isomorphism : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → Cartan.FoldedGateNormalChart.JacobiKernelZero dim surface normal force time → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → operator.IsInvertible

end Cartan.Spec
