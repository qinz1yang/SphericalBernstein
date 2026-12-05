import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- Agreement with a continuous scalar graph on a punctured open collar gives agreement of the sample closure with that graph throughout the collar. Every axial direction is reached as a limit of points on the graph. -/
def binding_disk_closure_through_axis : Prop :=
  ∀ (dim : ℕ) (samples : Set (Cartan.Sphere (dim + 5))) (scalar : Cartan.Vec 5 → ℝ) (diskWidth width : ℝ), 0 < width → width ≤ diskWidth → scalar 0 = 0 → ContinuousOn scalar (Metric.ball 0 diskWidth) → Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Ioo 0 width) samples (Cartan.BindingDiskAngularInversion.diskLocus dim scalar) → Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Iio width) (closure samples) (Cartan.BindingDiskAngularInversion.diskLocus dim scalar)

end Cartan.Spec
