import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- The oriented prescribed graph equation has a real-time C¹ residual from signed C²,¹⁄₈ heights to signed C⁰,¹⁄₈ data. Its height derivative is the forced patch Jacobi operator, and its local zero test works for every representative of the same trace. -/
def round_signed_graph_residual_derivative : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ collar : Cartan.SignedNormalHolderChart.Collar dim surface, ∃ residual : ℝ × collar.sections 2 → collar.sections 0, ContDiffAt ℝ 1 residual ((time : ℝ), 0) ∧ Cartan.SignedNormalHolderChart.JacobiAction collar normal force time ((fderiv ℝ residual ((time : ℝ), 0)).comp (ContinuousLinearMap.inr ℝ ℝ (collar.sections 2))) ∧ ∀ᶠ pair : unitInterval × collar.sections 2 in nhds (time, 0), ∀ offset : Cartan.Vec (dim + 6) → ℝ, Set.EqOn offset (collar.rep pair.2) (Cartan.Round.inSpace surface) → (residual ((pair.1 : ℝ), pair.2) = 0 ↔ Cartan.FoldedGateNormalChart.SignedEquation dim surface normal force pair.1 offset)

end Cartan.Spec
