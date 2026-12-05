import Cartan.Defs
import Cartan.Lib.RoundJacobiSchauderCharts

namespace Cartan.Spec

/-- The interior scalar Schauder estimate including drift and potential bounds the order-two Hölder jet on the unit ball by the order-zero load bound and the solution supremum on the radius-two ball. Both Hölder exponents are one eighth. -/
def linear_ball_full_exponent_schauder : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (lower upper cap : ℝ), 0 < lower → lower ≤ upper → 0 ≤ cap → ∃ constant : ℝ, 0 < constant ∧ ∀ (principal : Cartan.Vec dim → Cartan.Vec dim →L[ℝ] Cartan.Vec dim) (drift : Cartan.Vec dim → Cartan.Vec dim →L[ℝ] ℝ) (potential load sol : Cartan.Vec dim → ℝ) (loadBound heightBound : ℝ), 0 ≤ loadBound → 0 ≤ heightBound → Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball dim 2) 0 (1 / 8) cap principal → Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball dim 2) 0 (1 / 8) cap drift → Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball dim 2) 0 (1 / 8) cap potential → Cartan.EllipticRegularity.NondivergenceEquation (Cartan.RoundJacobiSchauderCharts.ball dim 2) lower upper principal (Cartan.RoundJacobiSchauderCharts.principalRhs drift potential load sol) sol → Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball dim 2) 0 (1 / 8) loadBound load → (∀ point ∈ Cartan.RoundJacobiSchauderCharts.ball dim 2, |sol point| ≤ heightBound) → Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball dim 1) 2 (1 / 8) (constant * (loadBound + heightBound)) sol

end Cartan.Spec
