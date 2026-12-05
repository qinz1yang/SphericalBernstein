import Cartan.Defs
import Cartan.Lib.MovingAngularTubeJets

namespace Cartan.Spec

/-- Along a spherical normal ray, the change of the weighted parallel trace is the height times the explicit principal-curvature and normal-speed-gradient coefficient of Lemma 7. The divided difference has the stated continuous limit at zero. -/
def angular_parallel_weighted_trace_difference : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (drift : ℝ → ℝ) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), base ∈ tube.patch → tube.radius ≤ Real.pi / 2 → tube.principalCoordinates base curvatures → (∀ height : ℝ, |height| < tube.radius → ∀ index, 0 < 1 - curvatures index * Real.tan height) → (∀ height : ℝ, |height| < tube.radius → tube.traceAt drift base height = tube.traceAt drift base 0 + height * tube.traceCoefficient base curvatures height) ∧ Filter.Tendsto (fun height : ℝ => (tube.traceAt drift base height - tube.traceAt drift base 0) / height) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (tube.traceCoefficient base curvatures 0))

end Cartan.Spec
