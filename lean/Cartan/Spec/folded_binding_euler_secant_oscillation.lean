import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- Four-jet closeness makes the angular oscillation of the unnormalized Euler secant error from the focal wall at most epsilon times the distance to the wall, uniformly in amplitude. -/
def folded_binding_euler_secant_oscillation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; let reference := Cartan.angularSlice moving param; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ roof : ℝ, Real.log 11 ≤ roof → ∀ epsilon : ℝ, 0 < epsilon → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ actual : Cartan.Field (Cartan.Vec 3), Cartan.FoldedBindingTrialFlux.FourJetsClose reference actual roof tolerance → ∀ time ∈ Set.Icc (Real.log 11) roof, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ amp : ℝ, |amp| ≤ 1 / 2 ^ 20 → let error := fun angle => Cartan.FoldedBindingTrialFlux.secant actual param time angle amp - Cartan.FoldedBindingTrialFlux.secant reference param time angle amp; |error label - error (Real.pi / 6)| ≤ epsilon * (Real.pi / 6 - label)

end Cartan.Spec
