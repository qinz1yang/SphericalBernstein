import Cartan.Defs
import Cartan.Lib.MovingAngularHessian

namespace Cartan.Spec

/-- For a jointly twice continuously differentiable density near zero amplitude whose change is supported in a fixed compact subset of the domain, the second derivative of its continuously weighted integral change is the integral of its weighted pointwise second derivative. -/
def compact_weighted_density_second_derivative : Prop :=
  ∀ (dim : ℕ) (domain carrier : Set (Cartan.Angular.Parameter dim)) (density : Cartan.Angular.Parameter dim → ℝ → ℝ) (weight : ℝ → ℝ) (second : Cartan.Angular.Parameter dim → ℝ), IsOpen domain → IsCompact carrier → carrier ⊆ domain → Continuous weight → (∀ point ∈ domain, ContDiffAt ℝ 2 (fun pair : ℝ × Cartan.Angular.Parameter dim => density pair.2 pair.1) (0, point)) → (∀ point ∈ domain, point ∉ carrier → ∀ amplitude, density point amplitude = density point 0) → (∀ point ∈ domain, HasDerivAt (deriv (density point)) (second point) 0) → HasDerivAt (deriv (fun amplitude => MeasureTheory.integral (MeasureTheory.volume.restrict domain) (fun point => weight point.1 * (density point amplitude - density point 0)))) (MeasureTheory.integral (MeasureTheory.volume.restrict domain) (fun point => weight point.1 * second point)) 0

end Cartan.Spec
