import Cartan.Defs
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- A classical solution of a scalar uniformly elliptic nondivergence equation with bounded Lipschitz coefficients and right side on the radius-two ball has a bounded second jet with Hölder exponent 1/8 on the unit ball. The bound may depend on the solution. -/
def lipschitz_nondivergence_hessian_one_eighth : Prop :=
  ∀ (dim : ℕ) (lower upper dataBound : ℝ) (coeff : Cartan.Vec dim → Cartan.Vec dim →L[ℝ] Cartan.Vec dim) (rhs sol : Cartan.Vec dim → ℝ), 2 < dim → 0 < lower → lower ≤ upper → let outer := Metric.ball (0 : Cartan.Vec dim) 2; Cartan.EllipticRegularity.NondivergenceEquation outer lower upper coeff rhs sol → Cartan.EllipticRegularity.HolderJetBound outer 0 1 dataBound coeff → Cartan.EllipticRegularity.HolderJetBound outer 0 1 dataBound rhs → ∃ bound : ℝ, 0 ≤ bound ∧ Cartan.EllipticRegularity.HolderJetBound (Metric.ball (0 : Cartan.Vec dim) 1) 2 (1 / 8) bound sol

end Cartan.Spec
