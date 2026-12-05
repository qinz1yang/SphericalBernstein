import Cartan.Defs
import Cartan.Lib.SpectralStripEnergy

namespace Cartan.Spec

/-- On the strip with linearly vanishing focal weight, every radially supported Lipschitz height vanishing on the seam can be approximated in weighted first-order energy by smooth compactly supported odd heights. The approximants are flat in an angular collar of the focal wall and stay in a fixed radial window. -/
def spectral_signed_strip_trial_density : Prop :=
  ∀ (height : ℝ × ℝ → ℝ) (lip : NNReal) (radius : ℝ), 0 < radius → LipschitzOnWith lip height ((Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) → (∀ radial : ℝ, height (radial, 0) = 0) → (∀ radial angular : ℝ, radius ≤ |radial| → angular ∈ Set.Icc (0 : ℝ) 1 → height (radial, angular) = 0) → ∀ tolerance : ℝ, 0 < tolerance → ∃ smooth : ℝ × ℝ → ℝ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) smooth ∧ HasCompactSupport smooth ∧ (∀ radial angular : ℝ, radius + 1 ≤ |radial| → smooth (radial, angular) = 0) ∧ (∀ radial angular : ℝ, smooth (radial, -angular) = -smooth (radial, angular)) ∧ (∃ width : ℝ, 0 < width ∧ width < 1 ∧ ∀ radial angular : ℝ, |angular - 1| ≤ width → smooth (radial, angular) = smooth (radial, 1)) ∧ Cartan.Spectral.stripEnergyError height smooth < ENNReal.ofReal tolerance

end Cartan.Spec
