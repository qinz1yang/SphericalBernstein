import Cartan.Defs
import Cartan.Lib.CylinderWindowFlux
import Cartan.Spec.cylinder_window_mass_transport

namespace Cartan.Spec

/-- The physical integrals on the affine unit cells sum to the iterated physical window integral. -/
def cylinder_window_integral_subdivision : Prop :=
  Cartan.Spec.cylinder_window_mass_transport → ∀ (moving : Cartan.MovingData) (param upper : ℝ), 0 ≤ param → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → ∀ test : Cartan.Folded.chamberTests, (∑ cell : Cartan.Cell .cylinder, Cartan.CylinderWindowFlux.physicalCell moving param upper test cell) = ∫ logq in (Real.log (Cartan.leftCut upper))..(Real.log 16), Cartan.MovingWindowForms.sliceValue moving param (-1/256) test.val logq

end Cartan.Spec
