import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- Along any continuously differentiable choice of height and velocity, a twice continuously differentiable density has continuously differentiable momentum and continuous height derivative. -/
def polar_euler_graph_momentum_regularity : Prop :=
  ∀ (density : Cartan.AxialFocalWeightedEuler.Density) (field : (ℝ × ℝ) → ℝ) (velocity : (ℝ × ℝ) → ℝ × ℝ) (point : ℝ × ℝ), ContDiffAt ℝ 2 density (point, field point, velocity point) → ContDiffAt ℝ 1 field point → ContDiffAt ℝ 1 velocity point → ContDiffAt ℝ 1 (fun base => Cartan.AxialFocalWeightedEuler.momentum density base (field base) (velocity base)) point ∧ ContinuousAt (fun base => deriv (fun height => density (base, height, velocity base)) (field base)) point

end Cartan.Spec
