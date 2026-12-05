import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Signed lower and upper comparisons for gradient, potential and mass forms transfer to a Hessian with a controlled relative error and a transported mass. The resulting shifts retain the unused energy margin and give exact negative index. -/
def spectral_transport_signed_comparisons : Prop :=
  ∀ (Space : Type) [AddCommGroup Space] [Module ℝ Space] (grad potential mass newMass hessian : QuadraticForm ℝ Space) (delta error shift scale : ℝ) (count : ℕ), 0 ≤ error → error ≤ delta → delta < 1 → 0 ≤ shift → 0 < scale → (∀ state, 0 ≤ grad state ∧ 0 ≤ potential state ∧ 0 ≤ newMass state ∧ newMass state ≤ scale * mass state) → (∀ state, |hessian state - (grad state - potential state)| ≤ error * (grad state + potential state)) → Cartan.Spectral.BracketsIndex count (fun state => grad state - ((1 + delta) / (1 - delta)) * potential state - shift * mass state) (fun state => grad state - ((1 - delta) / (1 + delta)) * potential state + shift * mass state) → let reserve := fun state => (delta - error) * (grad state + potential state); Cartan.Spectral.BracketsIndex count (fun state => hessian state - reserve state - ((1 - delta) * shift / scale) * newMass state) (fun state => hessian state + reserve state + ((1 + delta) * shift / scale) * newMass state) ∧ Cartan.Spectral.BracketsIndex count (fun state => hessian state) (fun state => hessian state)

end Cartan.Spec
