import Cartan.Defs
import Cartan.Lib.PhysicalRadialArea

namespace Cartan.Spec

/-- The derivative of the fiber area in a test direction is the radial mean Hessian paired with the base and test jets minus the trace times the test height, whenever the parallel factors are positive along the segment. -/
def parallel_area_radial_first_derivative : Prop :=
  ∀ (size : ℕ) (curv : Fin size → ℝ) (base test : Cartan.PhysicalDistanceMassForms.Jet size), (∀ scale ∈ Set.Icc (0 : ℝ) 1, ∀ index, 0 < Cartan.PhysicalDistanceMassForms.parallelFactor curv (scale * base.1) index) → fderiv ℝ (Cartan.PhysicalDistanceMassForms.areaRatio curv) base test = Cartan.PhysicalRadialArea.fiberMean curv base base test - Cartan.PhysicalDistanceMassForms.fiberTrace curv * test.1

end Cartan.Spec
