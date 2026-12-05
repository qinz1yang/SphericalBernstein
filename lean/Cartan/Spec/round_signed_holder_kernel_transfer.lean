import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- The smooth signed Jacobi kernel hypothesis transfers to injectivity of any collar operator realizing the forced Jacobi action. -/
def round_signed_holder_kernel_transfer : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → Cartan.FoldedGateNormalChart.JacobiKernelZero dim surface normal force time → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → ∀ height : collar.sections 2, operator height = 0 → height = 0

end Cartan.Spec
