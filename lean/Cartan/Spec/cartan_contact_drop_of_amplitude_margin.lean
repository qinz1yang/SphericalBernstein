import Cartan.Defs
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- A strict negative amplitude derivative with margin one on the closed amplitude window gives the finite signed contact drop for any fixed barrier shape, including at zero amplitude. -/
def cartan_contact_drop_of_amplitude_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (param logq label amp : ℝ) (shape : Cartan.Field ℝ), |amp| ≤ 1 / 2 ^ 20 → (∀ scale : ℝ, |scale| ≤ 1 / 2 ^ 20 → 1 < -deriv (fun height => Cartan.contactTrace (Cartan.angularSlice moving param) param (fun time angle => height * shape time angle) logq label) scale) → Cartan.Folded.contactDrop moving param logq label amp shape

end Cartan.Spec
