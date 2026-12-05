import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- Conjugating to the reference mass and summing the adjusted cylinder cells gives the physical window integral minus its exact left trace. Every shared flux cancels for arbitrary interior face constants. -/
def cartan_cylinder_minus_flux_balance : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → ∀ test : Cartan.Folded.chamberTests, Cartan.MovingWindowForms.adjustedValue moving param ref upper flux test = Cartan.MovingWindowForms.windowMinus moving param upper test

end Cartan.Spec
