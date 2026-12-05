import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- The fitted center mass dominates the distance to the wall divided by 4096. Its relative change under row preparation is at most one eighth, uniformly on the open binding chamber. -/
def folded_binding_center_mass_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ time label : ℝ, 11 ≤ Real.exp time → label ∈ Set.Ioo 0 (Real.pi / 6) → let original := Cartan.FoldedBindingTrialFlux.mass (Cartan.angularSlice moving param) time label; let actual := Cartan.FoldedBindingTrialFlux.mass (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) time label; (Real.pi / 6 - label) / 4096 ≤ original ∧ |actual - original| ≤ original / 8)

end Cartan.Spec
