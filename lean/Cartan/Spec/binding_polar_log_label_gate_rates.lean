import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- On one binding collar the closed slope gate bounds the sum of the absolute log and label derivatives by one thousandth on the open positive chamber. -/
def binding_polar_log_label_gate_rates : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), 0 < param → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∃ outer > (0 : ℝ), ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.BindingPolarChamber.LogLabelBound param outer (1 / 1000) height

end Cartan.Spec
