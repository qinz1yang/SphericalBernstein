import Cartan.Defs
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- Interior Schauder estimate in dimension greater than two: a classical C² solution u of Σ aⁱʲ ∂ᵢ∂ⱼu = f on a ball, with a symmetric uniformly elliptic coefficient matrix, coefficients and f bounded and α-Hölder (constant at most a bound) and |u| at most the bound, has a C^{2,β} bound on every smaller concentric ball, with β in (0,1] and the constant chosen before a, f and u. -/
def linear_nondivergence_interior_schauder : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.DivergenceJets.Space dim) (innerRadius outerRadius lower upper exponent bound : ℝ), 0 < innerRadius → innerRadius < outerRadius → 0 < lower → lower ≤ upper → 0 < exponent → exponent ≤ 1 → ∃ holderExponent constant : ℝ, 0 < holderExponent ∧ holderExponent ≤ 1 ∧ 0 ≤ constant ∧ ∀ (coeff : Cartan.DivergenceJets.Space dim → Cartan.DivergenceJets.Space dim →L[ℝ] Cartan.DivergenceJets.Space dim) (rhs : Cartan.DivergenceJets.Space dim → ℝ) (sol : Cartan.DivergenceJets.Space dim → ℝ), Cartan.EllipticRegularity.NondivergenceEquation (Metric.ball center outerRadius) lower upper coeff rhs sol → (∀ x ∈ Metric.ball center outerRadius, |sol x| ≤ bound) → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center outerRadius) 0 exponent bound coeff → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center outerRadius) 0 exponent bound rhs → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center innerRadius) 2 holderExponent constant sol

end Cartan.Spec
