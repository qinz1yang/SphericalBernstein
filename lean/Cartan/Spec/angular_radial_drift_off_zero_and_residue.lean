import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- For each positive parameter, the radial drift is continuously differentiable at every nonzero time with derivative at most zero there. Time times the drift tends to three divided by the parameter as time approaches zero from either side. -/
def angular_radial_drift_off_zero_and_residue : Prop :=
  ∀ (param : ℝ), 0 < param → (∀ time : ℝ, time ≠ 0 → ContDiffAt ℝ 1 (Cartan.AngularCylinder.radialDrift param) time ∧ deriv (Cartan.AngularCylinder.radialDrift param) time ≤ 0) ∧ Filter.Tendsto (fun time : ℝ => time * Cartan.AngularCylinder.radialDrift param time) (nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)) (nhds (3 / param))

end Cartan.Spec
