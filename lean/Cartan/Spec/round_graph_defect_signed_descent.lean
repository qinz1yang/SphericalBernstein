import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- The oriented graph defect is rotation invariant and reflection odd on the surface. A C¹ ambient realization by the fixed cutoff extension therefore lifts to the signed order-zero section space with the same patch values. -/
def round_graph_defect_signed_descent : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (values : ℝ × collar.sections 2 → Cartan.Vec (dim + 6) → ℝ) (ambient : ℝ × collar.sections 2 → Cartan.PhysicalHolderJetBounds.Ambient dim 0), (∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force pair.1 (collar.rep pair.2) (values pair)) → ContDiffAt ℝ 1 ambient (time, 0) → (∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), ∀ point, Cartan.PhysicalHolderJetBounds.valueMap (ambient pair) point = collar.cutoff point * values pair (collar.foot point)) → ∃ residual : ℝ × collar.sections 2 → collar.sections 0, ContDiffAt ℝ 1 residual (time, 0) ∧ ∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force pair.1 (collar.rep pair.2) (collar.rep (residual pair))

end Cartan.Spec
