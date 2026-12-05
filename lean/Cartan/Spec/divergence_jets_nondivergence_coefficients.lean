import Cartan.Defs
import Cartan.Lib.PhysicalDivergenceJets
import Cartan.Lib.EllipticInteriorRegularity

namespace Cartan.Spec

/-- A controlled solution v of the divergence equation on a ball with a C^{k+1,β} bound solves a nondivergence equation Σ aⁱʲ ∂ᵢ∂ⱼv = f on that ball whose coefficient a is A_p at the first jet of v (in the proof f = b − Σᵢ(Aⁱ_{xᵢ} + Aⁱ_v ∂ᵢv) at the first jet), and a and f satisfy C^{k,β} bounds on the same ball with a constant chosen before the flux, source and graph. -/
def divergence_jets_nondivergence_coefficients : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.DivergenceJets.Space dim) (radius firstBound buffer lower upper : ℝ) (bounds : ℕ → ℝ), 0 < radius → 0 ≤ firstBound → 0 < buffer → 0 < lower → lower ≤ upper → ∀ (order : ℕ) (exponent bound : ℝ), 0 < exponent → exponent ≤ 1 → ∃ constant : ℝ, 0 ≤ constant ∧ ∀ (flux : Cartan.DivergenceJets.Jet dim → Cartan.DivergenceJets.Space dim) (source : Cartan.DivergenceJets.Jet dim → ℝ) (graph : Cartan.DivergenceJets.Space dim → ℝ), Cartan.DivergenceJets.ControlledEquation (Metric.ball center radius) firstBound buffer lower upper bounds flux source graph → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) (order + 1) exponent bound graph → ∃ rhs : Cartan.DivergenceJets.Space dim → ℝ, Cartan.EllipticRegularity.NondivergenceEquation (Metric.ball center radius) lower upper (fun x => Cartan.DivergenceJets.slopeDerivative flux (Cartan.DivergenceJets.firstJet graph x)) rhs graph ∧ Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) order exponent constant (fun x => Cartan.DivergenceJets.slopeDerivative flux (Cartan.DivergenceJets.firstJet graph x)) ∧ Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) order exponent constant rhs

end Cartan.Spec
