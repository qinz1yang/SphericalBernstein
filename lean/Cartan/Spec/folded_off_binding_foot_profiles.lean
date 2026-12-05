import Cartan.Defs
import Cartan.Lib.OffBindingRayFeet

namespace Cartan.Spec

/-- A family of bounded heights with a common radius and label modulus has continuous normalized profiles on the axial ball times the unit matrix sphere. The profiles have a common Lipschitz bound on every smaller closed axial disk, including its center. -/
def folded_off_binding_foot_profiles : Prop :=
  ∀ (dim : ℕ), 1 < dim → ∀ heights : ℕ → Cartan.Field ℝ, (∀ index logq label, label ∈ Cartan.SharpContinuation.labels → |heights index logq label| ≤ Cartan.OffBindingRayFeet.width) → (∀ top : ℝ, 0 < top → ∃ constant : NNReal, ∀ index, Cartan.OffBindingGraphBoxes.RadiusLabelBound top constant (heights index)) → ∃ profiles : ℕ → Cartan.OffBindingRayFeet.Foot dim → ℝ, (∀ index, Cartan.OffBindingRayFeet.Profile (heights index) (profiles index)) ∧ ∀ cutoff : ℝ, 0 ≤ cutoff → cutoff < 1 → ∃ constant : NNReal, ∀ index, LipschitzOnWith constant (profiles index) (Cartan.OffBindingRayFeet.disk dim cutoff)

end Cartan.Spec
