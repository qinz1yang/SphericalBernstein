import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- Expanding the chart divergence equation gives the slope Hessian as its uniformly elliptic principal coefficient. The radius-two first jet and the closed height strip give common Hölder bounds for this coefficient and the forcing on every patch and at every time. -/
def physical_schauder_chart_linear_data : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (atlas : Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (exponent chartBound : ℝ), 0 < exponent → exponent ≤ 1 → 0 ≤ chartBound → ∃ lower upper dataBound : ℝ, 0 < lower ∧ lower ≤ upper ∧ 0 ≤ dataBound ∧ ∀ (index : Fin atlas.count) (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), ContDiff ℝ 2 height → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, 160 * |height point| ≤ 1 / 2000) → let chart := (atlas.patch index).chart; let graph := height ∘ chart; let domain := Cartan.PhysicalSchauderAtlas.ball (k + 4) 2; let coeff := fun point => Cartan.DivergenceJets.slopeDerivative (Cartan.PhysicalSchauderAtlas.flux chart normal (time : ℝ)) (Cartan.DivergenceJets.firstJet graph point); Cartan.EllipticRegularity.HolderJetBound domain 1 exponent chartBound graph → Cartan.PhysicalSchauderAtlas.ChartEquation chart normal (time : ℝ) graph domain → ∃ rhs : Cartan.Vec (k + 4) → ℝ, Cartan.EllipticRegularity.NondivergenceEquation domain lower upper coeff rhs graph ∧ (∀ point ∈ domain, |graph point| ≤ dataBound) ∧ Cartan.EllipticRegularity.HolderJetBound domain 0 exponent dataBound coeff ∧ Cartan.EllipticRegularity.HolderJetBound domain 0 exponent dataBound rhs

end Cartan.Spec
