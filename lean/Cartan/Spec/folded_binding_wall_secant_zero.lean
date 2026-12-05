import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- For every round section and all parameter, time and amplitude values, the unnormalized binding-trial Euler secant is zero at the positive focal wall. -/
def folded_binding_wall_secant_zero : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param time amp : ℝ), Cartan.FoldedBindingTrialFlux.secant (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param time (Real.pi / 6) amp = 0

end Cartan.Spec
