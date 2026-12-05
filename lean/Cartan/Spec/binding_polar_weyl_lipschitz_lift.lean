import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- A radius-preserving diagonal profile satisfying both focal wall identities lifts to all trace-free symmetric matrices. Its matrix displacement and its scalar keep the diagonal chord constant, including at repeated eigenvalues. -/
def binding_polar_weyl_lipschitz_lift : Prop :=
  ∀ (width : ℝ) (bound : NNReal) (profile : Cartan.Field (Cartan.Vec 3)), 0 < width → (∀ radial ∈ Set.Icc 0 width, ∀ label ∈ Cartan.SharpContinuation.labels, ‖profile radial label‖ = radial) → Cartan.BindingPolarChamber.FocalWalls width profile → Cartan.BindingPolarChamber.DisplacementChords width bound profile → ∃ (projection : Cartan.Vec 5 → Cartan.Vec 5) (vertical : Cartan.Vec 5 → ℝ), Cartan.BindingPolarChamber.ReadsMeridian width profile projection vertical ∧ LipschitzOnWith bound (fun key => projection key - key) (Metric.closedBall 0 width) ∧ LipschitzOnWith bound vertical (Metric.closedBall 0 width) ∧ ∀ key ∈ Metric.closedBall 0 width, ‖projection key‖ ^ 2 + vertical key ^ 2 = ‖key‖ ^ 2

end Cartan.Spec
