import Cartan.Defs
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- De Giorgi–Nash interior Hölder estimate in dimension greater than two: a classical C² solution u of div(a∇u) = div G on a ball, with a C¹ symmetric coefficient matrix a with ellipticity constants lower and upper, a C¹ field G, and |u|, |G| at most a bound, is Hölder continuous on every smaller concentric ball, with an exponent in (0,1] and a constant chosen before a, G and u. -/
def linear_divergence_form_interior_holder : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.DivergenceJets.Space dim) (innerRadius outerRadius lower upper bound : ℝ), 0 < innerRadius → innerRadius < outerRadius → 0 < lower → lower ≤ upper → ∃ exponent constant : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ 0 ≤ constant ∧ ∀ (coeff : Cartan.DivergenceJets.Space dim → Cartan.DivergenceJets.Space dim →L[ℝ] Cartan.DivergenceJets.Space dim) (field : Cartan.DivergenceJets.Space dim → Cartan.DivergenceJets.Space dim) (sol : Cartan.DivergenceJets.Space dim → ℝ), Cartan.EllipticRegularity.DivergenceFormSolution (Metric.ball center outerRadius) lower upper bound coeff field sol → ∀ x ∈ Metric.ball center innerRadius, ∀ y ∈ Metric.ball center innerRadius, |sol x - sol y| ≤ constant * ‖x - y‖ ^ exponent

end Cartan.Spec
