import Cartan.Defs
import Cartan.Lib.AxialAngularFlux

namespace Cartan.Spec

/-- The radial and normal-component derivatives of the compact weight give the signed force coefficient for arbitrary values of the mean curvature and axial bending. The identity includes the Gaussian weight at zero scale. -/
def angular_compact_weight_euler_scalar : Prop :=
  ∀ (scale : ℝ), scale ∈ Set.Icc 0 1 → ∀ height component : ℝ, height ∈ Set.Ioo 0 1 → height ^ 2 + component ^ 2 ≤ 1 → ∀ meanValue bend : ℝ, let weight := Cartan.Axial.compactWeight scale; let slope := Cartan.AngularResidual.componentSlope scale; component * deriv (fun radial => weight radial component) height + (1 - height ^ 2 - component ^ 2) * deriv (fun radial => slope radial component) height - 6 * height * slope height component + (component * slope height component - weight height component) * meanValue - deriv (slope height) component * bend = -(meanValue - (1 - scale) / (1 - (1 - scale) * component ^ 2) * bend - 3 * component / height) * weight height component / Cartan.Axial.normalLength scale component ^ 2

end Cartan.Spec
