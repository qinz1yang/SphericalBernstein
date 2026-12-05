import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- A jointly twice continuously differentiable density near the time-zero equator can be differentiated twice under its finite Hausdorff integral. The derivative of the ordinary first derivative is the integral of the given pointwise second derivative. -/
def cartan_equator_compact_integral_second_derivative : Prop :=
  ∀ (k : ℕ) (density : ℝ × Cartan.Vec (k + 6) → ℝ) (value : Cartan.Vec (k + 6) → ℝ), Cartan.area (Cartan.Polar.equator k) < ⊤ → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ 2 density (0, point)) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), HasDerivAt (deriv (fun time => density (time, point))) (value point) 0) → HasDerivAt (deriv (fun time => Cartan.Polar.equatorIntegral k (fun point => density (time, point)))) (Cartan.Polar.equatorIntegral k value) 0

end Cartan.Spec
