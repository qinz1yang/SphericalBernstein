import Cartan.Defs
import Cartan.Lib.AngularParallelRayFrame

namespace Cartan.Spec

/-- With orthonormal spatial label tangents and the indicated gradient at one point, the weighted trace is minus the sum of the spatial and unit-meridian Hessian diagonals plus drift times normal speed. -/
def angular_parallel_projected_frame_trace : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (drift : ℝ → ℝ) (base : Cartan.AngularCylinder.Point dim) (height : ℝ), base ∈ tube.patch → Orthonormal ℝ (tube.sliceFrame base) → Cartan.AngularCylinder.grad tube.distance (tube.ray base height) = (-tube.normalSpeed base, tube.rayNormal base height) → tube.traceAt drift base height = -(∑ index : Fin dim, tube.sliceHessianDiagonal base height index) - tube.meridianHessianDiagonal base height + drift base.1 * tube.normalSpeed base

end Cartan.Spec
