import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- Let X and N be arbitrary chart-data and normal-data maps from Euclidean n-space to Euclidean ambient space, both smooth at a base point z. For two heights smooth at z with equal value and first derivative there, their graph trace difference is the graph symbol contracted with their Hessian difference, including for singular chart data under the existing totalized formulas. -/
def round_graph_trace_hessian_difference : Prop :=
  ∀ (n amb : ℕ) (chart normal : Cartan.Round.Space n → Cartan.Round.Space amb) (base : Cartan.Round.Space n), ContDiffAt ℝ Cartan.Round.smoothOrder chart base → ContDiffAt ℝ Cartan.Round.smoothOrder normal base → ∀ height : Cartan.Round.Space n → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder height base → ∀ other : Cartan.Round.Space n → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder other base → height base = other base → fderiv ℝ height base = fderiv ℝ other base → Cartan.Round.graphTrace chart normal height base - Cartan.Round.graphTrace chart normal other base = ∑ row, ∑ col, Cartan.Round.graphSymbol chart normal height base row col * (Cartan.Round.second height base row col - Cartan.Round.second other base row col)

end Cartan.Spec
