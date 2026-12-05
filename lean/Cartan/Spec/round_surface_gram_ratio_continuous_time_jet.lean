import Cartan.Defs
import Cartan.Lib.RoundGramVariation

namespace Cartan.Spec

/-- On a common open time interval about zero the selected Gram ratio is twice differentiable in time and its value and first two time derivatives are jointly continuous on the interval times the surface. -/
def round_surface_gram_ratio_continuous_time_jet : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))), Cartan.Round.ClosedSurface dim surface → ∀ (normal : Cartan.Round.Space (dim + 2) → Cartan.Round.Space (dim + 2)) (speed : Cartan.Round.Space (dim + 2) → ℝ), Cartan.Round.SmoothAlong dim (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong dim (Cartan.Round.inSpace surface) speed → ∃ radius : ℝ, 0 < radius ∧ Cartan.RoundGramVariation.ContinuousTimeJetOn (Cartan.RoundGramVariation.surfaceRatio surface normal speed) surface radius

end Cartan.Spec
