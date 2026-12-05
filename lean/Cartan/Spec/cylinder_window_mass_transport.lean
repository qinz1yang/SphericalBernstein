import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- For every nonnegative parameter the radial mass is positive and its logarithmic derivative in log radius is (3 + param - 5 exp(2 logq)) / (exp(2 logq) + param), including the Gaussian case. -/
def cylinder_window_mass_transport : Prop :=
  ∀ (param : ℝ), 0 ≤ param → ∀ logq : ℝ, 0 < Cartan.MovingWindowForms.radialMass param logq ∧ HasDerivAt (Cartan.MovingWindowForms.radialMass param) (Cartan.MovingWindowForms.radialMass param logq * ((3 + param - 5 * Real.exp (2 * logq)) / (Real.exp (2 * logq) + param))) logq

end Cartan.Spec
