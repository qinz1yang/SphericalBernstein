import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- An injective signed forced Jacobi operator at a compact cooriented solution gives a local branch of physical images with arbitrarily small ambient two-jet representatives. A finite jet neighborhood suffices for uniqueness among all smooth signed normal solutions. -/
def round_signed_prescribed_implicit_graph : Prop :=
  ∀ (dim : ℕ) (surface : Cartan.FoldedGateImages.Surface dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim (surface : Set _) normal → Cartan.FoldedCenterPreparation.SignedForce dim force → Cartan.FoldedGateNormalChart.SignedEquation dim (surface : Set _) normal force time 0 → Cartan.FoldedGateNormalChart.JacobiKernelZero dim (surface : Set _) normal force time → ∀ tolerance : ℝ, 0 < tolerance → ∃ branch : unitInterval → Cartan.FoldedGateImages.Surface dim, branch time = surface ∧ ContinuousAt branch time ∧ (∀ᶠ next in nhds time, ∃ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset ∧ Cartan.FoldedGateNormalChart.SmallJet dim (surface : Set _) 2 tolerance offset ∧ Cartan.FoldedGateNormalChart.SignedEquation dim (surface : Set _) normal force next offset ∧ (branch next : Set _) = Cartan.Round.graph (surface : Set _) normal offset) ∧ ∃ order : ℕ, ∃ radius : ℝ, 0 < radius ∧ ∀ᶠ next in nhds time, ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim (surface : Set _) order radius offset → Cartan.FoldedGateNormalChart.SignedEquation dim (surface : Set _) normal force next offset → Cartan.Round.graph (surface : Set _) normal offset = (branch next : Set _)

end Cartan.Spec
