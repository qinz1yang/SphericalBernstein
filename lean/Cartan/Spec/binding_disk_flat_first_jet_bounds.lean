import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- On the open matrix ball, a disk with zero first jet and Hessian norm at most M has gradient norm at most M times the radius and absolute value at most M times the squared radius. -/
def binding_disk_flat_first_jet_bounds : Prop :=
  ∀ diskWidth > (0 : ℝ), ∀ bound > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, Cartan.BindingDiskAngularInversion.DiskBounds diskWidth bound scalar → ∀ matrix ∈ Metric.ball (0 : Cartan.Vec 5) diskWidth, DifferentiableAt ℝ scalar matrix ∧ ‖fderiv ℝ scalar matrix‖ ≤ bound * ‖matrix‖ ∧ |scalar matrix| ≤ bound * ‖matrix‖ ^ 2

end Cartan.Spec
