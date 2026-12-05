import Cartan.Defs
import Cartan.Lib.CylinderWindowFlux
import Cartan.Spec.cylinder_window_mass_transport

namespace Cartan.Spec

/-- The outward flux at the four exterior sides is exactly the physical left trace with coefficient tailExponent times timeWeight divided by four. -/
def cylinder_window_exterior_trace : Prop :=
  Cartan.Spec.cylinder_window_mass_transport → ∀ (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → ∀ test : Cartan.Folded.chamberTests, Cartan.CylinderWindowFlux.exteriorFlux (Cartan.CylinderWindowFlux.radialFace param ref upper flux test) (Cartan.CylinderWindowFlux.angularFace param ref upper flux test) = Cartan.tailExponent upper / 4 * Cartan.timeWeight param (Real.log (Cartan.leftCut upper)) * ∫ label in (0 : ℝ)..(Real.pi / 6), Real.cos (3 * label) * test.val (Real.log (Cartan.leftCut upper), label) ^ 2

end Cartan.Spec
