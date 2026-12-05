import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- Small smooth normal perturbations of a physical scalar chart have a common disk and Hessian bound. For invariant and reflected images the disk function is invariant under conjugation, odd, and has zero first jet at the binding. -/
def folded_binding_perturbed_scalar_charts : Prop :=
  ∀ (dim : ℕ), 8 ≤ dim → ∀ (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ initial > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, scalar 0 = 0 → ContDiffOn ℝ Cartan.Round.smoothOrder scalar (Metric.ball 0 initial) → Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Iio initial) base (Cartan.BindingDiskAngularInversion.diskLocus dim scalar) → ∃ width > (0 : ℝ), ∃ bound > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → let image := Cartan.Round.graph base normal offset; (Cartan.invariant image ∧ Cartan.sigma '' image = image) → ∃ perturbed : Cartan.Vec 5 → ℝ, Cartan.BindingDiskAngularInversion.DiskBounds width bound perturbed ∧ Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Iio width) image (Cartan.BindingDiskAngularInversion.diskLocus dim perturbed)

end Cartan.Spec
